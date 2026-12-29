#!/usr/bin/env python3
"""Verify exact interval inequalities and source consistency, without Lean."""
import json
import re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
TARGETS=['pow_ge_two_mul','strict_excess_window','intermediate_nonreconstructible']

def strip_comments(s):
    out=[];i=depth=0
    while i<len(s):
        if s.startswith('/-',i):depth+=1;i+=2
        elif depth and s.startswith('-/',i):depth-=1;i+=2
        elif depth:i+=1
        elif s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
        else:out.append(s[i]);i+=1
    assert depth==0
    return ''.join(out)

def signatures(text):
    x={}
    for name in TARGETS:
        m=re.search(r'(?m)^theorem '+name+r'\b',text)
        assert m,name
        end=text.index(':= by',m.start())
        x[name]=re.sub(r'\s+',' ',text[m.start():end].strip())
    return x

def source_check():
    a=(ROOT/'lean/palomar/IntermediateExcess/Challenge.lean').read_text()
    b=(ROOT/'lean/palomar/IntermediateExcess/Solution.lean').read_text()
    assert signatures(a)==signatures(b)
    assert re.findall(r'^import (.+)$',a,re.M)==['LinearCFI.Main']
    for path in (ROOT/'lean/IntermediateExcess').glob('*.lean'):
        clean=strip_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',clean),path
    assert len(re.findall(r'\bsorry\b',strip_comments(a)))==3
    assert not re.search(r'\b(sorry|admit|axiom)\b',strip_comments(b))
    conf=json.loads((ROOT/'lean/palomar/IntermediateExcess/comparator.json').read_text())
    assert conf['theorem_names']==['IntermediateExcessChallenge.'+n for n in TARGETS]
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    return {'source_targets':3,'challenge_holes':3,'library_or_solution_holes':0,
            'scope':'source inspection and independent arithmetic checks','dependency':'upstream PR #466'}

def main():
    src=source_check()
    for r in range(4,2001):
        E=4*r-10
        U=2**(r-1)*(r-1)-2*r
        assert 2*r<=2**(r-1) and 3<E<U
    out={'source':src, 'range':[4,2000], 'arithmetic_cases_checked':1997,
         'r4_example':{'excess':6,'upper':16},'passed':True}
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
