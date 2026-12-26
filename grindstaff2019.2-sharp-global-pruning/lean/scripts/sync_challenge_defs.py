#!/usr/bin/env python3
"""Static statement/definition checks. This does not execute Lean."""
from pathlib import Path
import argparse,json,re

ROOT=Path(__file__).resolve().parents[1]
TARGETS=json.loads((ROOT/'scripts/targets.json').read_text())
DEF=ROOT/'GlobalPruning/Defs.lean'
CH=ROOT/'palomar/GlobalPruning/Challenge.lean'
SO=ROOT/'palomar/GlobalPruning/Solution.lean'
BEGIN='-- BEGIN COPIED DEFINITIONS\n'
END='-- END COPIED DEFINITIONS\n'


def header(text,name):
    m=re.search(r'\btheorem\s+'+re.escape(name)+r'\b([\s\S]*?)\s*:=\s*by',text)
    assert m, f'Missing statement: {name}'
    return re.sub(r'\s+',' ',m.group(1)).strip()


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    ch=CH.read_text();defs=DEF.read_text();copied=ch.split(BEGIN,1)[1].split(END,1)[0]
    if copied != defs:
        if args.check:raise AssertionError('Copied definition block differs')
        CH.write_text(ch.split(BEGIN,1)[0]+BEGIN+defs+END+ch.split(END,1)[1]);ch=CH.read_text()
    so=SO.read_text()
    for t in TARGETS:
        source=(ROOT/f"GlobalPruning/{t['module']}.lean").read_text()
        assert header(source,t['name'])==header(ch,t['alias'])==header(so,t['alias']),t['alias']
    assert re.findall(r'^import (.+)$',ch,re.M)==['Mathlib']
    assert len(re.findall(r'\bsorry\b',ch))==len(TARGETS)
    scanned=[]
    for f in (ROOT/'GlobalPruning').glob('*.lean'):
        scanned.append(f)
    scanned.append(SO)
    for f in scanned:
        txt=re.sub(r'/\*[\s\S]*?\*/','',f.read_text())
        txt=re.sub(r'--[^\n]*','',txt)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',txt),str(f)
    cfg=json.loads((ROOT/'palomar/GlobalPruning/comparator.json').read_text())
    assert cfg['theorem_names']==['GlobalPruningChallenge.'+t['alias'] for t in TARGETS]
    print(f'PASS: {len(TARGETS)} identical statement headers; exact copied definitions; no proof admissions.')
    print('Lean elaboration, kernel verification and runtime axiom audit were not run.')

if __name__=='__main__':main()
