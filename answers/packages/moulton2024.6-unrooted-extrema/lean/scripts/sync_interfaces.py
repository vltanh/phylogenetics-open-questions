"""Produce/check literal independent Challenge/Solution copies, without Lean compilation."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
SOURCES=['Defs.lean','Trees.lean','Bounds.lean','Sharp.lean']

def combined():
    parts=[]
    for name in SOURCES:
        s=(ROOT/'Unrooted'/name).read_text()
        s=re.sub(r'^import .*\n','',s,flags=re.M)
        s=s.replace('namespace Unrooted','namespace UnrootedChallenge').replace('end Unrooted','end UnrootedChallenge')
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
    config=dict(challenge_module='Unrooted.Challenge',solution_module='Unrooted.Solution',
                theorem_names=['UnrootedChallenge.'+n for n in names],
                definition_names=['UnrootedChallenge.'+n for n in
                    ['Twig', 'Twig.leaves', 'Twig.Valid', 'View', 'View.Valid', 'View.near', 'View.far', 'View.product', 'View.taxa', 'pa', 'fp', 'paRatio', 'fpRatio', 'paGap', 'fpGap', 'score', 'Twig.star', 'comb', 'shortView']],
                permitted_axioms=['propext','Quot.sound','Classical.choice'],enable_nanoda=True)
    return {'Solution.lean':sol,'Challenge.lean':chal,'comparator.json':json.dumps(config,indent=2)+'\n'},names


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    files,names=expected()
    for name,text in files.items():
        p=ROOT/'palomar/Unrooted'/name
        if args.check:
            assert p.read_text()==text, f'Interface drift: {name}'
        else: p.write_text(text)
    for f in [*(ROOT/'Unrooted').glob('*.lean'),ROOT/'palomar/Unrooted/Solution.lean']:
        text=f.read_text();text=re.sub(r'/\-.*?\-/','',text,flags=re.S);text=re.sub(r'--[^\n]*','',text)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',text),f'Forbidden proof token in {f}'
    assert files['Challenge.lean'].count('  sorry')==len(names)
    print(f'{len(names)} matched independent targets; 19 copied definitions/types; no proof holes in library/Solution.')

if __name__=='__main__': main()
