"""Produce/check literal independent Challenge/Solution copies, without Lean compilation."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
SOURCES=['Defs.lean','Linear.lean','Circular.lean']

def combined():
    parts=[]
    for name in SOURCES:
        s=(ROOT/'Pauplin'/name).read_text()
        s=re.sub(r'^import .*\n','',s,flags=re.M)
        s=s.replace('namespace Pauplin','namespace PauplinChallenge').replace('end Pauplin','end PauplinChallenge')
        parts.append(s.strip())
    return 'import Mathlib\n\n'+'\n\n'.join(parts)+'\n'


def challenge(solution):
    names=[]
    blocks=[]
    for block in solution.split('\n\n'):
        match=re.search(r'^(?:theorem|lemma) (\w+)',block,re.M)
        if match:
            names.append(match.group(1))
            start=block.index(':=',match.start())
            block=block[:start]+':= by\n  sorry'
        blocks.append(block)
    return '\n\n'.join(blocks),names


def expected():
    sol=combined()
    chal,names=challenge(sol)
    config=dict(challenge_module='Pauplin.Challenge',solution_module='Pauplin.Solution',
                theorem_names=['PauplinChallenge.'+n for n in names],
                definition_names=['PauplinChallenge.'+n for n in
                    ['nextTaxon','prevTaxon','separation','pairVector','cutMap','indexMap',
                     'sourceIndex','cycleWeights','extractionColumn','RightInverse',
                     'rowSums','correctedInverse','Feasible','ForcedZero','forcedMap',
                     'faceMap','feasibleDirections']],
                permitted_axioms=['propext','Quot.sound','Classical.choice'],enable_nanoda=True)
    return {'Solution.lean':sol,'Challenge.lean':chal,'comparator.json':json.dumps(config,indent=2)+'\n'},names


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    files,names=expected()
    for name,text in files.items():
        p=ROOT/'palomar/Pauplin'/name
        if args.check:
            assert p.read_text()==text, f'Interface drift: {name}'
        else: p.write_text(text)
    for f in [*(ROOT/'Pauplin').glob('*.lean'),ROOT/'palomar/Pauplin/Solution.lean']:
        text=f.read_text();text=re.sub(r'/\-.*?\-/','',text,flags=re.S);text=re.sub(r'--[^\n]*','',text)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text),f'Forbidden proof token in {f}'
    assert files['Challenge.lean'].count('  sorry')==len(names)
    print(f'{len(names)} matched independent targets; 17 copied definitions; no proof holes in library/Solution.')

if __name__=='__main__': main()
