#!/usr/bin/env python3
"""Compare the proof library against the independent Challenge and Solution."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
MODULES=['Spectral','Calibration','Trees','Crossings','Family','Blocks','Separation']
NAMESPACE='GeodesicNNIGapChallenge'

def canonical():
    pieces=[]
    for name in MODULES:
        text=(ROOT/f'GeodesicNNIGap/{name}.lean').read_text()
        text=re.sub(r'(?m)^import .*\n','',text)
        text=re.sub(r'(?m)^noncomputable section\n','',text)
        text=re.sub(r'(?m)^(?:namespace|end) GeodesicNNIGap\n','',text)
        text=text.replace("open GeodesicNNIGap.Tree",f"open {NAMESPACE}.Tree")
        pieces.append(f'/- Module {name}.lean -/\n'+text.strip()+'\n')
    return 'import Mathlib\n\nnoncomputable section\n\nnamespace '+NAMESPACE+'\n\n'+'\n'.join(pieces)+'\nend '+NAMESPACE+'\n'

def targets(source):
    declarations=list(re.finditer(r'(?m)^theorem ([\w.]+)',source))
    entries=[]
    for d in declarations:
        sep=re.search(r'\s:=\s',source[d.end():]);assert sep
        eq=d.end()+sep.start()+1
        begin=d.end()+sep.end()
        nxt=re.search(r'(?m)^(?:/--|/-!|/\- Canonical module:|private theorem |theorem |def |abbrev |inductive |structure |end |namespace |open )',source[begin:])
        end=begin+nxt.start() if nxt else len(source)
        while end>begin and source[end-1]=='\n':end-=1
        entries.append({'name':d.group(1),'signature':source[d.start():eq].rstrip(),
                        'proof_begin':eq+2,'proof_end':end})
    return entries

def outputs():
    solution=canonical();entries=targets(solution);challenge=solution
    for item in reversed(entries):
        challenge=challenge[:item['proof_begin']]+' by\n  sorry'+challenge[item['proof_end']:]
    return solution,challenge,entries

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true');args=parser.parse_args()
    solution,challenge,entries=outputs();folder=ROOT/'palomar/GeodesicNNIGap'
    for name,text in [('Solution.lean',solution),('Challenge.lean',challenge)]:
        p=folder/name
        if args.write:p.write_text(text)
        else:assert p.read_text()==text,str(p)+' differs from independent canonical replay'
    config=json.loads((folder/'comparator.json').read_text())
    assert config['theorem_names']==[NAMESPACE+'.'+e['name'] for e in entries]
    assert [e['signature'] for e in targets(challenge)]==[e['signature'] for e in entries]
    assert challenge.count('  sorry')==len(entries)
    assert not re.search(r'\b(sorry|admit)\b',solution)
    assert not re.search(r'(?m)^\s*axiom\s',solution)
    print(f'{len(entries)} independent target signatures and full Solution replay synchronized')
if __name__=='__main__':main()
