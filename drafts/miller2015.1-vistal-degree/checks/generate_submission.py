#!/usr/bin/env python3
"""Reproduce independent standalone proof/challenge files; never run Lean."""
from pathlib import Path
import argparse,json,re

ROOT=Path(__file__).resolve().parents[1]
MODULES=['Nonsquare','BaseChange','Primitive','RadicalStep','Tower','Geometry','Main']
NS='VistalDegreeChallenge'
COMMAND=re.compile(r'^(?:import |noncomputable section|open |namespace |section(?: |$)|end(?: |$)|attribute |variable |local |def |structure |lemma |theorem |/[-*])',re.M)
DECL=re.compile(r'^(lemma|theorem)\s+([A-Za-z0-9_]+)\b',re.M)

def body(name):
    s=(ROOT/'lean/VistalDegree'/f'{name}.lean').read_text()
    return re.sub(r'^import [^\n]+\n','',s,flags=re.M).lstrip().replace('VistalDegree','VistalDegreeChallenge')

def generated():
    sol='import Mathlib\n\n/-! Independent replay. Source-reviewed draft; Lean not compiled. -/\n\n'
    chal='import Mathlib\n\n/-! Independent challenge. All theorem/lemma proof obligations must be filled.\nDefinitions are copied exactly from the source; no solution import is used. -/\n\n'
    targets=[]
    for name in MODULES:
        s=body(name)
        namespace=[]
        for line in s.splitlines():
            if line.startswith('namespace '): namespace.append(line.split()[1])
            elif line.startswith('end ') and namespace and line.split()[1]==namespace[-1]: namespace.pop()
        edits=[]
        for m in DECL.finditer(s):
            command_end=next((x.start() for x in COMMAND.finditer(s,m.end()) if x.start()>m.start()),len(s))
            chunk=s[m.start():command_end]
            split=chunk.index(':=')
            signature=chunk[:split].rstrip()
            # Declarations inside RadicalStage are the only nested target namespace.
            prefix=s[:m.start()]
            nested=prefix.rfind('namespace RadicalStage')>prefix.rfind('end RadicalStage')
            fullname=NS+'.'+('RadicalStage.' if nested else '')+m.group(2)
            targets.append({'name':fullname,'module':name,'kind':m.group(1),'signature':signature})
            edits.append((m.start(),command_end,signature+' := by\n  sorry\n\n'))
        c=s
        for a,b,replacement in reversed(edits): c=c[:a]+replacement+c[b:]
        sol+=f'/- SOURCE MODULE: {name} -/\n'+s.rstrip()+'\n\n'
        chal+=f'/- SOURCE MODULE: {name} -/\n'+c.rstrip()+'\n\n'
    return sol.rstrip()+'\n',chal.rstrip()+'\n',targets

def strip_comments(s):
    out=[];i=0;depth=0
    while i<len(s):
        if s.startswith('/-',i): depth+=1;i+=2
        elif depth and s.startswith('-/',i): depth-=1;i+=2
        elif depth:
            if s[i]=='\n': out.append('\n')
            i+=1
        elif s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
        else: out.append(s[i]);i+=1
    assert depth==0,'unclosed block comment'
    return ''.join(out)

def check_nesting(s,label):
    stack=[]
    for n,line in enumerate(strip_comments(s).splitlines(),1):
        line=line.strip()
        if line.startswith('namespace '): stack.append(('namespace',line.split()[1],n))
        elif line=='noncomputable section' or line=='section': stack.append(('section',None,n))
        elif line.startswith('section '): stack.append(('section',line.split()[1],n))
        elif line=='end' or line.startswith('end '):
            assert stack,(label,n,'unmatched end')
            kind,name,start=stack.pop();given=line.split()[1:]
            if given: assert name==given[0],(label,n,'named end closes wrong/anonymous scope',kind,name,start)
    assert not stack,(label,'unclosed scopes',stack)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    sol,chal,targets=generated()
    dest=ROOT/'lean/palomar/VistalDegree';dest.mkdir(parents=True,exist_ok=True)
    files={dest/'Solution.lean':sol,dest/'Challenge.lean':chal,
           ROOT/'checks/targets.json':json.dumps(targets,indent=2,ensure_ascii=False)+'\n'}
    for p,text in files.items():
        if args.check: assert p.read_text()==text,f'Generated replay mismatch: {p}'
        else:p.write_text(text)
    for name in MODULES:
        s=(ROOT/'lean/VistalDegree'/f'{name}.lean').read_text()
        check_nesting(s,name)
        assert not re.search(r'\b(sorry|admit|axiom)\b',strip_comments(s)),name
    check_nesting(sol,'Solution');check_nesting(chal,'Challenge')
    assert not re.search(r'\b(sorry|admit|axiom)\b',strip_comments(sol))
    assert len(re.findall(r'\bsorry\b',strip_comments(chal)))==len(targets)
    assert set(re.findall(r'^import (.+)$',sol,re.M))=={'Mathlib'}
    assert set(re.findall(r'^import (.+)$',chal,re.M))=={'Mathlib'}
    assert len({t['name'] for t in targets})==len(targets)
    print(f'{len(MODULES)} modules; {len(targets)} exact targets; independent replay and namespace/section nesting pass.')

if __name__=='__main__':main()
