#!/usr/bin/env python3
"""Generate and statically check independent Challenge/Solution proof replay.

Every definition is retained at its original dependency position. Challenge
replaces only complete top-level theorem bodies; Solution repeats the full
source. This checks text correspondence, not Lean elaboration.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / 'TimeTreeLimit'
DEST = ROOT / 'palomar' / 'TimeTreeLimit'
DECL = re.compile(r'^(theorem|def|abbrev|structure|inductive|namespace|end|'
                  r'noncomputable|section|open|variable|set_option)\b', re.M)


def clean(source):
    return source.rstrip()+'\n'


def without_imports(source):
    return clean(re.sub(r'^import [^\n]+\n', '', source, flags=re.M).strip())


def ordered_modules():
    files = {p.stem:p for p in LIB.glob('*.lean')}
    ordered, seen, active = [], set(), set()
    def visit(name):
        if name in seen:return
        assert name not in active, f'import cycle: {name}'
        active.add(name)
        source=files[name].read_text()
        for dependency in re.findall(r'^import TimeTreeLimit\.(\w+)',source,re.M):
            visit(dependency)
        active.remove(name);seen.add(name);ordered.append((name,source))
    visit('Defs')
    for name in sorted(files):visit(name)
    return ordered


def theorem_spans(source):
    declarations=list(DECL.finditer(source))
    for k,match in enumerate(declarations):
        if match.group(1)!='theorem':continue
        name=re.match(r'theorem (\w+)\b',source[match.start():]).group(1)
        proof=source.index(':=',match.start())
        end=declarations[k+1].start() if k+1<len(declarations) else len(source)
        assert proof<end, f'missing proof assignment: {name}'
        yield name,match.start(),proof,end


def challenge_module(source):
    spans=list(theorem_spans(source))
    result=source
    for name,start,proof,end in reversed(spans):
        result=result[:proof]+':= by\n  sorry\n\n'+result[end:]
    return result


def strip_comments(source):
    depth,out,i=0,[],0
    while i<len(source):
        if source.startswith('/-',i):depth+=1;i+=2
        elif depth and source.startswith('-/',i):depth-=1;i+=2
        elif not depth and source.startswith('--',i):
            i=source.find('\n',i)
            if i<0:break
        elif depth:i+=1
        else:out.append(source[i]);i+=1
    assert not depth,'unclosed Lean block comment'
    return ''.join(out)


def check_sections(source):
    """Catch unmatched namespace/noncomputable-section endings without Lean."""
    stack=[]
    for line in strip_comments(source).splitlines():
        if match:=re.match(r'^namespace\s+(\w+)\s*$',line):
            stack.append(match.group(1))
        elif re.match(r'^(?:noncomputable\s+)?section(?:\s+\w+)?\s*$',line):
            words=line.split();stack.append(None if words[-1]=='section' else words[-1])
        elif match:=re.match(r'^end(?:\s+(\w+))?\s*$',line):
            assert stack,'unmatched end'
            expected=stack.pop()
            assert match.group(1)==expected,(match.group(1),expected)
    assert not stack,f'unclosed scopes: {stack}'


def generated():
    modules=ordered_modules()
    targets=[(module,name,source[start:proof].rstrip())
        for module,source in modules
        for name,start,proof,end in theorem_spans(source)]
    assert len({name for _,name,_ in targets})==len(targets)
    names=['TimeTreeLimit.'+name for _,name,_ in targets]
    solution=clean('import Mathlib\n\n'
        '/-! Standalone full proof replay. No Challenge or library import.\n'
        'Source-reviewed uncompiled draft; no kernel verification claimed. -/\n\n'
        +'\n'.join('/- Source module: '+module+'.lean -/\n'+without_imports(source)
                  for module,source in modules))
    challenge=clean('import Mathlib\n\n'
        '/-! Independent challenge. All definitions and theorem signatures are\n'
        'copied from canonical sources; only theorem proofs are placeholders. -/\n\n'
        +'\n'.join('/- Source module: '+module+'.lean -/\n'
                  +without_imports(challenge_module(source)) for module,source in modules))
    challenge_signatures=[(name,challenge[start:proof].rstrip())
        for name,start,proof,end in theorem_spans(challenge)]
    assert challenge_signatures==[(name,sig) for _,name,sig in targets]
    normalize=lambda text:re.sub(r'\s+',' ',strip_comments(text)).strip()
    assert normalize(challenge)==normalize(challenge_module(solution)), \
        'a definition or statement differs between Challenge and Solution'
    for module,source in modules:
        assert not re.search(r'\b(sorry|admit|axiom)\b',strip_comments(source)),module
        check_sections(source)
    assert not re.search(r'\b(sorry|admit|axiom)\b',strip_comments(solution))
    assert len(re.findall(r'\bsorry\b',strip_comments(challenge)))==len(targets)
    assert 'import TimeTreeLimit' not in challenge+solution
    check_sections(challenge);check_sections(solution)
    comparator={'challenge_module':'TimeTreeLimit.Challenge',
        'solution_module':'TimeTreeLimit.Solution','theorem_names':names,
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True}
    audit=clean('\n'.join('import TimeTreeLimit.'+module for module,_ in modules)
        +'\n\n/-! Supplied runtime audit. Not executed in this source review. -/\n\n'
        +'\n'.join('#print axioms '+name for name in names))
    return {DEST/'Challenge.lean':challenge,DEST/'Solution.lean':solution,
        DEST/'comparator.json':json.dumps(comparator,indent=2)+'\n',
        ROOT/'scripts'/'Audit.lean':audit},len(modules),len(targets)


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true')
    args=parser.parse_args();files,modules,targets=generated()
    for path,text in files.items():
        if args.check:assert path.read_text()==text,f'out of sync: {path.relative_to(ROOT)}'
        else:path.parent.mkdir(parents=True,exist_ok=True);path.write_text(text)
    print(f'{modules} canonical modules; {targets} independent targets; '
          'definitions, signatures and full replay agree; no library/Solution holes')


if __name__=='__main__':main()
