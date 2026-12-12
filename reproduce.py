#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the T4 proof package on Linux x86-64 using a pinned Lean distribution."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
LOCK = json.loads((ROOT / 'versions.json').read_text())
LEAN = 'lean-' + LOCK['lean'] + '-linux'


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def check(path, expected):
    if digest(path) != expected:
        raise ValueError('SHA-256 mismatch for ' + str(path))
    return path


def imports(path):
    # This small reader targets only the import headers in this snapshot.
    return re.findall(r'^(?:public )?import (?:all )?(\S+)', path.read_text(), re.M)


def inspect_sources(project, mathlib=None):
    """Check the complete local import graph and all directly imported Mathlib paths."""
    config = tomllib.loads((project / 'lakefile.toml').read_text())
    roots = {lib['name']: lib.get('srcDir', '.') for lib in config['lean_lib']}
    files = {}
    with (ROOT / 'provenance/sources.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            name = row['file_in_integration']
            path = check(project / name, row['included_sha256'])
            matching = []
            for module, src in roots.items():
                p = path.relative_to(project)
                if p.is_relative_to(src):
                    parts = p.relative_to(src).with_suffix('').parts
                    if parts[0] == module:
                        matching.append('.'.join(parts))
            if len(matching) != 1 or matching[0] in files:
                raise ValueError('Ambiguous or missing source root for ' + name)
            files[matching[0]] = path
    if len(files) != 823:
        raise ValueError('Incomplete dependency inventory')
    seen, ext = set(), set()
    def visit(name):
        if name == 'Mathlib' or name.startswith('Mathlib.'):
            if mathlib is not None:
                path = mathlib.joinpath(*name.split('.')).with_suffix('.lean')
                if not path.is_file():
                    raise FileNotFoundError(path)
            ext.add(name)
        elif name not in seen:
            seen.add(name)
            for dep in imports(files[name]):
                visit(dep)
    targets = []
    for dep in imports(ROOT / 'T4Complete.lean'):
        visit(dep)
        if dep in files:
            targets.append('+' + dep + ':olean')
    if seen != files.keys() or len(ext) != 621:
        raise ValueError('Unexpected import graph')
    print(f'Checked {len(seen)} local modules and {len(ext)} explicit Mathlib imports.',
          flush=True)
    return targets


def download(url, target):
    expected = LOCK['sha256'][target.name]
    if not target.exists():
        temp = target.with_name(target.name + '.part')
        subprocess.run(['curl', '-fLsS', '--retry', '3', '-o', str(temp), url],
                       check=True)
        check(temp, expected).replace(target)
    return check(target, expected)


def unpack(file, dest):
    dest.mkdir(parents=True, exist_ok=False)
    subprocess.run(['tar', '-xf', file, '--strip-components=1', '-C', dest],
                   check=True)


def restore(base, downloads, sources_only):
    project = base / 'integration'
    runtime = base / 'runtime'
    mathlib = runtime / 'mathlib4'
    base.mkdir(parents=True, exist_ok=False)
    downloads.mkdir(parents=True, exist_ok=True)
    shutil.copytree(ROOT / 'integration', project, ignore=shutil.ignore_patterns('.lake'))
    url = 'https://codeload.github.com/leanprover-community/mathlib4/tar.gz/' + LOCK['mathlib']
    unpack(download(url, downloads / 'mathlib.tar.gz'), mathlib)
    manifest = check(mathlib / 'lake-manifest.json', LOCK['mathlib_manifest_sha256'])
    packages = json.loads(manifest.read_text())['packages']
    local = json.loads((project / 'lake-manifest.json').read_text())
    if {p['name'] for p in local['packages']} != {'mathlib'} | {p['name'] for p in packages}:
        raise ValueError('Local path manifest differs from Mathlib package list')
    def fetch(package):
        url = package['url'].replace('https://github.com/', 'https://codeload.github.com/')
        file = download(url + '/tar.gz/' + package['rev'], downloads / (package['name'] + '.tar.gz'))
        unpack(file, mathlib / '.lake/packages' / package['name'])
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(fetch, packages))
    for dep in local['packages']:
        if not (project / dep['dir'] / dep['configFile']).is_file():
            raise FileNotFoundError(dep['dir'])
    if sources_only:
        return
    url = ('https://github.com/leanprover/lean4/releases/download/v' + LOCK['lean'] +
           '/' + LEAN + '.tar.zst')
    unpack(download(url, downloads / 'lean.tar.zst'), runtime / LEAN)


def build(base, targets, jobs):
    project = base / 'integration'
    mathlib = base / 'runtime/mathlib4'
    tools = base / 'runtime' / LEAN / 'bin'
    env = os.environ.copy()
    for name in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT']:
        env.pop(name, None)
    env['PATH'] = str(tools) + os.pathsep + env['PATH']
    env['LEAN_NUM_THREADS'] = str(jobs)
    version = subprocess.check_output([tools / 'lean', '--version'], env=env, text=True)
    if LOCK['lean_commit'] not in version:
        raise ValueError('Wrong Lean version: ' + version)
    def lake(*args, **kwargs):
        return subprocess.run([tools / 'lake', *args], env=env, cwd=project,
                              text=True, check=True, **kwargs)
    # Use the root local-path manifest so that no dependency checkout is updated.
    lake('build', 'cache')
    cache_env = env.copy()
    for key in ['LEAN_PATH', 'LEAN_SRC_PATH']:
        cache_env[key] = lake('env', 'printenv', key, stdout=subprocess.PIPE).stdout.strip()
    subprocess.run([mathlib / '.lake/build/bin/cache', 'get',
                    '--repo=leanprover-community/mathlib4'], cwd=mathlib,
                   env=cache_env, check=True)
    print('Building the proof prerequisites. See prerequisites.log for output.', flush=True)
    with (base / 'prerequisites.log').open('w') as log:
        lake('--no-cache', '--fail-fast', 'build', *targets, stdout=log,
             stderr=subprocess.STDOUT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', nargs='?', type=Path,
                        help='New output directory. With --base this holds audit logs only.')
    parser.add_argument('--jobs', type=int, default=1, help='Lean threads (default 1)')
    parser.add_argument('--downloads', type=Path, help='Optional directory of pinned downloads')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check-only', action='store_true',
                      help='Validate the bundled sources offline, without invoking Lean')
    mode.add_argument('--sources-only', action='store_true',
                      help='Also extract and validate Mathlib sources, without invoking Lean')
    mode.add_argument('--base', type=Path, help='Use an existing prepared directory with '
                      'runtime/ and integration/ including built prerequisite modules')
    opt = parser.parse_args()
    if opt.jobs < 1 or (not opt.check_only and opt.directory is None):
        parser.error('Give a positive thread count and an output directory for a build.')
    for record in (ROOT / 'SOURCE_SHA256').read_text().splitlines():
        expected, name = record.split('  ', 1)
        check(ROOT / name, expected)
    if opt.check_only:
        inspect_sources(ROOT / 'integration')
        return
    output = opt.directory.resolve()
    if output.is_relative_to(ROOT / 'integration'):
        parser.error('Choose an output directory outside the bundled integration tree.')
    if opt.base:
        base = opt.base.resolve()
        check(base / 'runtime/mathlib4/lake-manifest.json', LOCK['mathlib_manifest_sha256'])
        inspect_sources(base / 'integration', base / 'runtime/mathlib4')
    else:
        base = output
        downloads = (opt.downloads or base / 'downloads').resolve()
        restore(base, downloads, opt.sources_only)
        targets = inspect_sources(base / 'integration', base / 'runtime/mathlib4')
        if opt.sources_only:
            return
        build(base, targets, opt.jobs)
        output = base / 'verification'
    subprocess.run([sys.executable, ROOT / 'verify.py', '--base', base, '--output', output,
                    '--jobs', str(opt.jobs), '--replay'], check=True)


if __name__ == '__main__':
    main()
