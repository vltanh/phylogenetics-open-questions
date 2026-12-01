#!/usr/bin/env python3
"""Exact independent checks plus source/package alignment (not Lean compilation)."""
from pathlib import Path
from fractions import Fraction
import argparse,importlib.util,json,re,subprocess,sys
from exact_finite_dp import independently_check,check_quartic_grids,cross_count
ROOT=Path(__file__).resolve().parents[1]

def strip_comments(text):
    out=[];i=0;depth=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2
        elif depth and text.startswith('-/',i):depth-=1;i+=2
        elif depth:i+=1
        elif text.startswith('--',i):
            j=text.find('\n',i);i=len(text) if j<0 else j
        else:out.append(text[i]);i+=1
    assert depth==0,'unclosed block comment'
    return ''.join(out)

def source_check():
    subprocess.run([sys.executable,str(ROOT/'lean/scripts/sync_targets.py'),'--check'],check=True)
    files=list((ROOT/'lean/FourLeaf').glob('*.lean'))+[ROOT/'lean/palomar/FourLeaf/Solution.lean']
    for file in files:
        text=strip_comments(file.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',text),file
        assert text.rstrip().endswith('end FourLeaf') or text.rstrip().endswith('end FourLeafChallenge'),file
    ch=strip_comments((ROOT/'lean/palomar/FourLeaf/Challenge.lean').read_text())
    assert len(re.findall(r'\bsorry\b',ch))==16
    assert re.findall(r'^import (.+)$',ch,re.M)==['Mathlib']
    config=json.loads((ROOT/'lean/palomar/FourLeaf/comparator.json').read_text())
    assert len(config['theorem_names'])==16
    assert config['permitted_axioms']==['propext','Quot.sound','Classical.choice']
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    mathlib=next(p for p in manifest['packages'] if p['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    return {'library_modules':len(files)-1,'exact_targets':16,'library_or_solution_holes':0,
      'challenge_holes':16,'Lean_kernel_verification':'see checks/integration-verification.json'}

def complete_check():
    checks=0
    for r in (4,5):
        n=1;count=0
        for h in range(9):
            exact=Fraction(5*n**4-21*n**3+16*n,210) if r==4 else Fraction(6*n**4-31*n**3+25*n,248)
            assert exact==count,(r,h,n,exact,count)
            count=r*count+cross_count((n,)*r)
            n*=r;checks+=1
    return {'complete_tree_counts':checks,'maximum_height':8}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--source-only',action='store_true');a=ap.parse_args()
    out={'source':source_check()}
    if not a.source_only:
        out['independent_enumeration']=independently_check(8)
        out['quartic_grid']=check_quartic_grids(30)
        out['closed_counts']=complete_check()
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
