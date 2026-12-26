#!/usr/bin/env python3
"""Synchronize independent definitions and matching Palomar theorem headers."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[2]
LIB = ROOT / 'lean/ShrinkingEdge'
PAL = ROOT / 'lean/palomar/ShrinkingEdge'
END = '\nend\nend ShrinkingEdgeChallenge\n'


def headers(text):
    return {m.group(1): m.group(0).rsplit(' :=', 1)[0]
            for m in re.finditer(r'^theorem\s+(\w+)[\s\S]*? :=', text, re.M)}


def shared_definitions():
    text = (LIB / 'Defs.lean').read_text().replace(
        'namespace ShrinkingEdge', 'namespace ShrinkingEdgeChallenge').replace(
        'end ShrinkingEdge', 'end ShrinkingEdgeChallenge')
    assert text.endswith(END)
    text = text[:-len(END)]
    for file, block in [('ModelDefs.lean', 'MODEL'), ('PhyloDefs.lean', 'PHYLOGENETIC'), ('GeneralDefs.lean', 'GENERAL')]:
        source = (LIB / file).read_text()
        text += '\n\n' + source.split('-- BEGIN SHARED ' + block + ' DEFINITIONS\n', 1)[1].split(
            '-- END SHARED ' + block + ' DEFINITIONS', 1)[0]
    return text + '\nopen Filter\n'


def run():
    targets = json.loads((ROOT / 'checks/targets.json').read_text())
    canonical = headers('\n'.join(p.read_text() for p in sorted(LIB.glob('*.lean'))))
    (PAL / 'Challenge.lean').write_text(shared_definitions() + '\n\n' + '\n\n'.join(
        canonical[t] + ' := by\n  sorry' for t in targets) + END)
    solution = ('import ShrinkingEdge.Main\n\nnamespace ShrinkingEdgeChallenge\n'
                'open ShrinkingEdge Filter\nopen scoped BigOperators\nnoncomputable section\n\n')
    solution += '\n\n'.join(canonical[t] + ' := by\n  apply ShrinkingEdge.' + t +
                            ' <;> assumption' for t in targets)
    (PAL / 'Solution.lean').write_text(solution + END)
    comparator = {'challenge_module': 'ShrinkingEdge.Challenge',
                  'solution_module': 'ShrinkingEdge.Solution',
                  'theorem_names': ['ShrinkingEdgeChallenge.' + t for t in targets],
                  'definition_names': [],
                  'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
                  'enable_nanoda': True}
    (PAL / 'comparator.json').write_text(json.dumps(comparator, indent=2) + '\n')
    (ROOT / 'lean/scripts/Audit.lean').write_text('import ShrinkingEdge.Main\n\n' +
        '\n'.join('#print axioms ShrinkingEdge.' + t for t in targets) + '\n')
    print('Synchronized', len(targets), 'targets')


if __name__ == '__main__':
    run()
