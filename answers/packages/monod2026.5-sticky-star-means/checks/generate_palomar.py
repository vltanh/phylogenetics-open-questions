"""Regenerate or compare the statements exported to Comparator."""
import argparse
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1] / 'lean'
PROOF = LEAN / 'StickyStar'
OUTPUT = LEAN / 'palomar' / 'StickyStar'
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
        decl = re.search(r'^(?:omit ([^\n]*?) in\s+(?:/--(?:(?!-/)[\s\S])*-/\s*)?)?theorem ' + re.escape(src) + r'\b',text,re.M)
        start = decl.end()
        binders = ''.join(v+'\n' for v in re.findall(r'^variable .*$',text[:decl.start()],re.M))
        skip = 'omit '+decl[1]+' in\n' if decl[1] else ''
        sign = re.split(r' :=(?= rfl\b| by\b|\n)',text[start:],maxsplit=1)[0].rstrip()
        yield item['target'], 'section\n' + binders + skip + 'theorem ' + item['target'] + sign + ' := by', src


def generated():
    items = list(signatures())
    for which in ('Challenge', 'Solution'):
        modules = ["Defs","SpikeDefs","CutDefs"] if which == 'Challenge' else ["Margin","Thresholds"]
        imports = ''.join('public import StickyStar.' + m + '\n' for m in modules)
        code = ('module\n\n' + imports + '\n'
                '@[expose] public section\nnamespace StickyStarChallenge\n'
                'open StickyStar\nopen MeasureTheory Finset\nexport StickyStar (Array Symmetric oscillation)\n\n')
        for name, signature, src in items:
            explicit = args(signature.split('theorem ' + name, 1)[1])
            term = 'sorry' if which == 'Challenge' else 'exact StickyStar.' + src + (' ' + explicit if explicit else '')
            code += signature + '\n  ' + term + '\nend\n\n'
        yield OUTPUT / (which + '.lean'), code + 'end StickyStarChallenge\n'
    cfg = dict(challenge_module='StickyStar.Challenge',
               solution_module='StickyStar.Solution',
               theorem_names=['StickyStarChallenge.'+x for x, _, _ in items],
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
