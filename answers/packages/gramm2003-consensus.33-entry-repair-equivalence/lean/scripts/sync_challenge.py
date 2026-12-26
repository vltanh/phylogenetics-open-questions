#!/usr/bin/env python3
"""Copy independent definitions and exact target signatures into Palomar files."""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'palomar' / 'EntryRepair'
TARGETS = [
    ('Equivalence', 'weighted_budget_equivalence', 'cells weight M P budget'),
    ('Graph', 'consistent_iff_fits', 'M side'),
    ('Graph', 'erase_graph_induced', 'M mask u v'),
    ('Graph', 'erased_graph_iff_assembly', 'M mask'),
    ('Graph', 'removal_budget_iff_graph', 'cells weight M budget'),
]

def source(module):
    return (ROOT / 'EntryRepair' / (module + '.lean')).read_text()

def span(s, start, stop):
    return s[s.index(start):s.index(stop, s.index(start))].rstrip()

def render():
    defs = source('Defs')
    graph = source('Graph')
    defs += '\nnamespace EntryRepair\n\nvariable {R C A P : Type}\n\n'
    defs += span(graph, 'def ConsistentPartition', 'theorem fits_consistent') + '\n\n'
    defs += span(graph, 'abbrev Vertex', '/-- Erasing cells performs')
    defs += '\n\nend EntryRepair\n'
    common = '\nnamespace EntryRepairChallenge\n\nopen EntryRepair\n\nvariable {R C A P : Type} [DecidableEq A]\n\n'
    challenge = defs + common
    solution = 'module\n\npublic import EntryRepair.Main\n\n@[expose] public section\n' + common
    for module, name, args in TARGETS:
        statement = re.search(r'\btheorem ' + name + r'\b.*?\s:= by', source(module), re.S).group(0)
        prefix = 'omit [DecidableEq A] in\n' if name == 'consistent_iff_fits' else ''
        challenge += prefix + statement + '\n  sorry\n\n'
        solution += prefix + statement + '\n  exact EntryRepair.' + name + ' ' + args + '\n\n'
    return {
        'Challenge.lean': challenge + 'end EntryRepairChallenge\n',
        'Solution.lean': solution + 'end EntryRepairChallenge\n',
    }

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--check', action='store_true')
    args = p.parse_args()
    for name, content in render().items():
        path = DEST / name
        if args.check:
            assert path.read_text() == content, f'Out of sync: {path}'
        else:
            path.write_text(content)
    print('PASS: Palomar definitions and theorem signatures match the library.')
