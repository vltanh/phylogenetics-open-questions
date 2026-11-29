#!/usr/bin/env python3
"""Generate/check independent primitive GTR definitions for the Palomar Challenge."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]

def declaration(module, name):
    text = (ROOT / 'F81Alignment' / (module + '.lean')).read_text()
    pattern = r'^(?:def|abbrev|structure) ' + re.escape(name) + r'(?=[ :(])'
    match = re.search(pattern, text, re.M)
    if not match:
        raise ValueError(f'Missing declaration {module}.{name}')
    tail = text[match.start():]
    next_decl = re.search(r'\n(?=(?:/--|theorem |def |abbrev |structure |namespace |end |-- BEGIN|-- END))', tail)
    return (tail[:next_decl.start()] if next_decl else tail).rstrip() + '\n'

def expected_text():
    parts = [r'''module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open scoped BigOperators NNReal Matrix.Norms.Operator
namespace GTRAlignment
''']
    for module, name in [
        ('GTRSemigroup', 'State'), ('GTRSemigroup', 'Frequencies'),
        ('GTRGenerator', 'RateMatrix'), ('GTRGenerator', 'Generator'),
        ('GTRQuartet', 'canonicalIndex'), ('GTRQuartet', 'Column'), ('GTRQuartet', 'Alignment'),
        ('GTRQuartet', 'QuartetLengths'), ('GTRQuartet', 'row'),
        ('GTRQuartet', 'input'), ('GTRQuartet', 'Fits'),
        ('GTRQuartet', 'FullColumn'), ('GTRQuartet', 'NoAllGapColumns'),
        ('GTRLower', 'equalPendantLengths'), ('GTRLower', 'firstColumn'),
        ('GTRLower', 'secondColumn'), ('GTRLower', 'witnessAlignment'),
        ('GTRSeparation', 'QuartetLengths.StrictlyPositive')]:
        parts.append(declaration(module, name))
    parts.append('namespace Generator\n')
    parts.append(declaration('GTRGenerator', 'transition'))
    raw = (ROOT / 'F81Alignment/GTRRaw.lean').read_text()
    parts.append(raw.split('-- BEGIN RAW PRUNING DEFINITIONS\n', 1)[1]
        .split('-- END RAW PRUNING DEFINITIONS', 1)[0].rstrip() + '\n')
    parts.append('end Generator\nnamespace K2P\n')
    for name in ['uniform', 'rates', 'generator', 'central', 'pendant']:
        parts.append(declaration('GTRK2P', name))
    parts.append('end K2P\n')
    parts.append(declaration('GTRSeparation', 'witnessLengths'))
    parts.append('end GTRAlignment\n')
    return '\n'.join(parts)

if __name__ == '__main__':
    target = ROOT / 'palomar/F81Alignment/GTRDefinitions.lean'
    expected = expected_text()
    if '--write' in sys.argv:
        target.write_text(expected)
    elif target.read_text() != expected:
        raise SystemExit('GTR Challenge definitions differ from the primitive library definitions')
    print('GTR Challenge primitive definitions match the library exactly')
