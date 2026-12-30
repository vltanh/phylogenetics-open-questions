"""Regenerate or compare the statements exported to Comparator."""
import argparse
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1] / 'lean'
PROOF = LEAN / 'BinetCounts'
OUTPUT = LEAN / 'palomar' / 'BinetCounts'
MAP = Path(__file__).with_name('target-map.json')


def args(stmt):
 s=stmt.strip()
 names=[]
 while s[0] in '({[':
  d={'(':')','{':'}','[':']'}[s[0]]
  lev=1
  for i in range(1,len(s)):
   lev+=(s[i]==s[0])-(s[i]==d)
   if not lev:break
  if s[0]=='(':names.extend(s[1:i].split(':')[0].strip().split())
  s=s[i+1:].strip()
 assert s.startswith(':'),s
 return ' '.join(names)


def signatures():
    for item in json.loads(MAP.read_text()):
        text = (PROOF / (item['module'] + '.lean')).read_text()
        src = item['source']
        start = re.search(r'^\s*theorem ' + re.escape(src) + r'\b',text,re.M).end()
        sign = re.split(r' :=(?= rfl\b| by\b|\n)',text[start:],maxsplit=1)[0].rstrip()
        if item['module'] in ('RootCuts', 'Walk'):
            binders = '(E : Edges) [DecidableRel E] (X : Taxa)' if item['module'] == 'RootCuts' else '(F H : ℕ → ℕ)'
            sign = ' ' + binders + sign
        if src == 'networkAt_iff':
            sign = ' {E : Edges} {X : Taxa}' + sign
        yield item['target'], 'theorem ' + item['target'] + sign + ' := by', src


def generated():
    items = list(signatures())
    for which in ('Challenge', 'Solution'):
        modules = ["TreeDefs","WalkDefs"] if which == 'Challenge' else ["Main"]
        imports = ''.join('public import BinetCounts.' + m + '\n' for m in modules)
        code = ('module\n\n' + imports + '\n'
                '@[expose] public section\nnamespace BinetCountsChallenge\n'
                'open BinetCounts\nopen Finset\n\n')
        for name, signature, src in items:
            explicit = args(signature[len('theorem ' + name):])
            term = 'sorry' if which == 'Challenge' else 'exact BinetCounts.' + src + (' ' + explicit if explicit else '')
            code += signature + '\n  ' + term + '\n\n'
        yield OUTPUT / (which + '.lean'), code + 'end BinetCountsChallenge\n'
    cfg = dict(challenge_module='BinetCounts.Challenge',
               solution_module='BinetCounts.Solution',
               theorem_names=['BinetCountsChallenge.'+x for x, _, _ in items],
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
