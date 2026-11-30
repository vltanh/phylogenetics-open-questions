#!/usr/bin/env python3
"""Generate or check literal standalone copies; does not invoke Lean."""
from pathlib import Path
import argparse
import json
import re

LEAN = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'Moments', 'Posterior', 'Unbounded', 'Coordinates']
HEADER = 'import Mathlib\n\nnoncomputable section\nopen Set MeasureTheory Filter\nopen scoped ENNReal\nnamespace PriorRegionChallenge\n\n'


def body(text):
    return text.split('namespace PriorRegion\n',1)[1].rsplit('end PriorRegion',1)[0].strip()


def declarations(text):
    matches = list(re.finditer(r'^theorem ([A-Za-z0-9_]+)',text,re.M))
    out=[]
    for i,m in enumerate(matches):
        end=matches[i+1].start() if i+1<len(matches) else len(text)
        chunk=text[m.start():end]
        # A preceding doc comment for the next declaration belongs to that declaration.
        if '/--' in chunk: chunk=chunk[:chunk.index('/--')]
        chunk=chunk.rstrip()
        header=chunk.split(':= by',1)[0].rstrip()
        out.append((m.group(1),header,chunk))
    return out


def expected():
    pieces=[body((LEAN/'PriorRegion'/f'{name}.lean').read_text()) for name in MODULES]
    decls=[]
    for piece in pieces[1:]: decls.extend(declarations(piece))
    challenge=HEADER+pieces[0]+'\n\n'+'\n\n'.join(h+' := by\n  sorry' for _,h,_ in decls)+'\n\nend PriorRegionChallenge\n'
    solution=HEADER+'\n\n'.join(pieces)+'\n\nend PriorRegionChallenge\n'
    names=['PriorRegionChallenge.'+n for n,_,_ in decls]
    config={'challenge_module':'PriorRegion.Challenge','solution_module':'PriorRegion.Solution',
            'theorem_names':names,'definition_names':[],
            'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    audit='module\npublic meta import Lean.Elab.Command\n'+''.join(
        f'import all PriorRegion.{m}\n' for m in MODULES+['Solution'])
    audit+='''
open Lean Elab Command
namespace PriorAudit
meta def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
meta def selected : List Name := [
'''+',\n'.join(f'  ``{ns}.{n}' for n,_,_ in decls for ns in ['PriorRegion','PriorRegionChallenge'])+'''
]
elab "#auditPrior" : command => do
  let env ← getEnv
  let mut checked : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`PriorRegion).isPrefixOf m && m != `PriorRegion.Challenge then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        unless axs.all (allowed.contains ·) do
          throwError m!"Forbidden axiom dependency for {c}: {axs}"
        checked := checked.insert c
  for n in selected do
    let axs ← liftCoreM <| collectAxioms n
    unless axs.all (allowed.contains ·) do
      throwError m!"Forbidden axiom dependency for {n}: {axs}"
    let names := ", ".intercalate (axs.toList.map toString)
    logInfo s!"'{n}' depends on axioms: [{names}]"
  logInfo s!"Enforced axiom allowlist for {checked.size} library declarations and {selected.length} selected targets."
end PriorAudit
#auditPrior
'''
    return {'palomar/PriorRegion/Challenge.lean':challenge,
            'palomar/PriorRegion/Solution.lean':solution,
            'palomar/PriorRegion/comparator.json':json.dumps(config,indent=2)+'\n',
            'scripts/Audit.lean':audit},decls


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    outputs,decls=expected()
    for name,data in outputs.items():
        p=LEAN/name
        if args.check:
            assert p.read_text()==data, f'outdated copy: {name}'
        else:
            p.parent.mkdir(parents=True,exist_ok=True);p.write_text(data)
    for p in [*(LEAN/'PriorRegion').glob('*.lean'),LEAN/'palomar/PriorRegion/Solution.lean']:
        s=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
        s=re.sub(r'--[^\n]*','',s)
        assert not re.search(r'\b(sorry|admit|axiom|implemented_by|unsafe)\b',s),str(p)
    assert len({n for n,_,_ in decls})==len(decls)
    print(f'{len(decls)} standalone target headers and all shared definitions match; no proof admissions or custom axioms.')


if __name__=='__main__':main()
