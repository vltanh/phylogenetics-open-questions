#!/usr/bin/env python3
"""Keep all Challenge model definitions byte-for-byte identical to the library."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
BEGIN = '-- BEGIN SHARED DEFINITIONS\n'
END = '-- END SHARED DEFINITIONS\n'


def namespace_body(relative):
    text = (ROOT / relative).read_text()
    return text[text.index('namespace BinaryPLR'):text.rindex('end BinaryPLR') + len('end BinaryPLR')]


def shared_definitions():
    defs = namespace_body('BinaryPLR/Defs.lean')
    witnesses = (ROOT / 'BinaryPLR/Witnesses.lean').read_text()
    witnesses = witnesses[witnesses.index('namespace BinaryPLR'):witnesses.index('theorem label_admissible')].rstrip() + '\n\nend BinaryPLR'
    weights = namespace_body('BinaryPLR/Weights.lean')
    real = (ROOT / 'BinaryPLR/Real.lean').read_text()
    plr = next(line for line in real.splitlines() if line.startswith('def plr '))
    return '\n\n'.join([defs, witnesses, weights, 'namespace BinaryPLR\n\n' + plr + '\n\nend BinaryPLR'])


def main():
    path = ROOT / 'palomar/BinaryPLR/Challenge.lean'
    text = path.read_text()
    left = text.index(BEGIN) + len(BEGIN)
    right = text.index(END)
    expected = shared_definitions() + '\n'
    if '--check' in sys.argv:
        assert text[left:right] == expected, 'Challenge definitions differ from the library'
        print('Challenge definitions exactly match all library model definitions.')
    else:
        path.write_text(text[:left] + expected + text[right:])
        print('Synchronized Challenge definitions.')


if __name__ == '__main__':
    main()
