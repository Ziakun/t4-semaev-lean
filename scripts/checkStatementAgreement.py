#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check equality between the Challenge and Solution definitions."""

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    repository = Path(__file__).resolve().parents[1]
    challenge = (repository / 'Challenge.lean').read_text(encoding='utf-8')
    comparator = json.loads((repository / 'comparator.json').read_text(encoding='utf-8'))

    # Give the independent definitions qualified names so a second module
    # can load them alongside the implementation.
    definitions, separator, statements = challenge.partition('\nnamespace T4.Palomar\n')
    hasPlaceholder = re.search(r'^\s*(?:sorry|admit)\b', definitions, re.MULTILINE)
    if not separator or hasPlaceholder or not statements:
        raise ValueError('Challenge must put the specification before the public statements')
    if definitions.count('public import Mathlib\n') != 1:
        raise ValueError('expected one Mathlib import in Challenge')
    namespaces = {
        'EllipticCoverage': 'T4Reference.EllipticCoverage',
        'T4.Weighted': 'T4Reference.Weighted',
        'IntervalSums': 'T4Reference.IntervalSums',
    }
    for original, reference in namespaces.items():
        definitions = definitions.replace(original, reference)

    checks = []
    for name in comparator['definition_names']:
        original = next(prefix for prefix in namespaces if name.startswith(prefix + '.'))
        reference = namespaces[original] + name[len(original):]
        claim = f'example : @{name} = @{reference} :='
        if name == 'EllipticCoverage.M1SemaevSn.Sn':
            # Compare the public recursion equations without unfolding the
            # compiler-generated well-founded recursion auxiliaries.
            referenceNamespace = reference.removesuffix('.Sn')
            proof = f'''by
  funext n
  induction n with
  | zero => rw [{name}.eq_1, {referenceNamespace}.snInitialValues.1]
  | succ n ih =>
      match n with
      | 0 => rw [{name}.eq_2, {referenceNamespace}.snInitialValues.2.1]
      | 1 => rw [{name}.eq_3, {referenceNamespace}.snInitialValues.2.2.1]
      | 2 =>
          rw [{name}.eq_4, {referenceNamespace}.snInitialValues.2.2.2]
          rfl
      | n + 3 =>
          rw [{name}.eq_5, {referenceNamespace}.snResultant, ih]
          rfl'''
        else:
            proof = 'rfl'
        checks.append(f'{claim} {proof}')

    with tempfile.TemporaryDirectory(prefix='t4-agreement-') as directory:
        referenceSource = Path(directory) / 'T4ReferenceSpecification.lean'
        referenceObject = referenceSource.with_suffix('.olean')
        referenceSource.write_text(definitions, encoding='utf-8')
        lean = ['lake', 'env', 'lean', '--root=' + directory, '-DwarningAsError=true', '-DmaxRecDepth=4000']
        subprocess.run(lean + ['-o', str(referenceObject), str(referenceSource)], cwd=repository, check=True)

        source = Path(directory) / 'StatementAgreement.lean'
        imports = 'module\n\nimport T4ReferenceSpecification\nimport Solution\n\n'
        source.write_text(imports + '\n\n'.join(checks) + '\n', encoding='utf-8')
        environment = os.environ.copy()
        if environment.get('LEAN_PATH'):
            environment['LEAN_PATH'] = directory + os.pathsep + environment['LEAN_PATH']
        else:
            environment['LEAN_PATH'] = directory
        subprocess.run(lean + [str(source)], cwd=repository, env=environment, check=True)

    print(f'PASS {len(checks)} definition equality checks')


if __name__ == '__main__':
    main()
