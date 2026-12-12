#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check every axiom report emitted by T4Audit.lean."""

import argparse
import json
from pathlib import Path
import re


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('auditLog', type=Path)
    options = parser.parse_args()

    repository = Path(__file__).resolve().parents[1]
    source = (repository / 'T4Audit.lean').read_text(encoding='utf-8')
    comparator = json.loads((repository / 'comparator.json').read_text(encoding='utf-8'))
    allowedAxioms = set(comparator['permitted_axioms'])
    declarations = re.findall(r'^#print axioms (\S+)$', source, re.MULTILINE)
    required = set(comparator['theorem_names'])
    if len(declarations) != 23 or not required.issubset(declarations):
        parser.error('expected 20 source audit declarations and all three public statements')

    audit = options.auditLog.read_text(encoding='utf-8')
    entries = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         audit, re.MULTILINE)
    if [name for name, _ in entries] != declarations:
        parser.error('missing, duplicate or out-of-order axiom reports')

    for name, axioms in entries:
        unexpected = {axiom.strip() for axiom in axioms.split(',') if axiom.strip()} - allowedAxioms
        if unexpected:
            parser.error(f'{name} uses forbidden axioms {sorted(unexpected)}')

    print(f'PASS {len(entries)} axiom checks')


if __name__ == '__main__':
    main()
