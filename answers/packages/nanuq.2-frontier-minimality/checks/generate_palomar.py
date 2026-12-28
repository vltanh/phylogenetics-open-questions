"""Regenerate or compare the statements exported to Comparator."""
import argparse
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1] / 'lean'
PROOF = LEAN / 'SplitHexagon'
OUTPUT = LEAN / 'palomar' / 'SplitHexagon'
MODULES = ['Main','Descent','Bouquet','Criteria','Dart','Geodesic']


def signatures():
    for module in MODULES:
        text = (PROOF / (module + '.lean')).read_text()
        for m in re.finditer(r'^theorem (\w+)(\s+.*? := by)\s*\n', text, re.S | re.M):
            name = m[1]
            binder = ' {k : ℕ}' if name in ('isometric','distinguish','sizes') else ''
            yield name, 'theorem ' + name + binder + m[2]


def generated():
    items = list(signatures())
    for which in ('Challenge', 'Solution'):
        modules = ['Space','Patches'] if which == 'Challenge' else MODULES
        imports = ''.join('public import SplitHexagon.' + m + '\n' for m in modules)
        code = ('module\n\n' + imports + 'public import Nanuq.SplitsGraphs.Proposition30\n\n'
                '@[expose] public section\nnamespace SplitHexagonChallenge\n'
                'open SplitHexagon Nanuq External.DressHuson2004.CNA Finset\n\n')
        for name, signature in items:
            args = {'isometric':' s x y hx hy','sizes':' s','multiplicities':' k',
                    'strict_metric':' p x y hx hy','frontier_test':' h hc','edge_test':' h hp'}
            term = 'sorry' if which == 'Challenge' else 'exact SplitHexagon.' + name + args.get(name,'')
            code += signature + '\n  ' + term + '\n\n'
        yield OUTPUT / (which + '.lean'), code + 'end SplitHexagonChallenge\n'
    cfg = dict(challenge_module='SplitHexagon.Challenge',
               solution_module='SplitHexagon.Solution',
               theorem_names=['SplitHexagonChallenge.'+x for x, _ in items],
               definition_names=[], permitted_axioms=['propext','Quot.sound','Classical.choice'],
               enable_nanoda=True)
    yield OUTPUT/'comparator.json', json.dumps(cfg,indent=2)+'\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    for path, source in generated():
        if parser.parse_args().check:
            assert path.read_text() == source, path
        else:
            path.write_text(source)
