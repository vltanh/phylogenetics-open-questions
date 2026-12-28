#!/usr/bin/env python3
"""Create/check a self-contained Palomar Challenge and matching Solution types."""
from pathlib import Path
import argparse,json,re,zipfile

root=Path(__file__).resolve().parents[1]
out=root/'palomar'/'NonreversibleLogdet'
out.mkdir(parents=True,exist_ok=True)
modules={n:(root/'NonreversibleLogdet'/f'{n}.lean').read_text() for n in ['Kernel','Mixture','Main']}
def declaration(module,name,kind='theorem'):
    text=modules[module]
    pat=rf'^{kind} {name}\b'
    m=re.search(pat,text,re.M)
    if m is None:raise ValueError(name)
    tail=text[m.start():]
    if kind=='theorem':return tail.split(' := by',1)[0]
    boundary=re.search(r'\n\n(?=/--|lemma |theorem |def |abbrev |structure |end )',tail)
    return tail[:boundary.start() if boundary else len(tail)]

defs=[]
for name,kind in [('MarkovTransport','structure'),('StationaryKernel','abbrev'),('energy','def'),('gram','def'),('Nonconstant','def')]:
    defs.append(declaration('Kernel',name,kind))
for name in ['expected','EntriesIntegrable']:
    defs.append(declaration('Mixture',name,'def'))
defs.append(declaration('Main','logdetScore','def'))
shared='\n\n'.join(defs)
header='''import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
open Matrix MeasureTheory

noncomputable section

namespace NonreversibleLogdet
variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
variable (μ : Measure Ω)

'''
challenge=header+'-- BEGIN SHARED DEFINITIONS\n'+shared+'\n-- END SHARED DEFINITIONS\n\nend NonreversibleLogdet\n\n'
challenge+='namespace NonreversibleLogdetChallenge\nopen NonreversibleLogdet\nvariable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]\n\n'
solution='''import NonreversibleLogdet.Main

open scoped BigOperators
open Matrix MeasureTheory

noncomputable section

namespace NonreversibleLogdetChallenge
open NonreversibleLogdet
variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

'''
specs=[('Kernel','energy_gap','ρ π K hK f'),('Kernel','gram_contracts','ρ π hρ K P hK'),('Main','mixture_determinant_order','μ hμ ρ π P K hρ hK hProw hPinj hFarInj hNearInt hFarInt x hx S hS hKpos'),('Main','logdetScore_lt_of_det_lt','d g hd A B hA hAB')]
for module,name,args in specs:
    statement=declaration(module,name)
    challenge+=statement+' := by\n  sorry\n\n'
    solution+=statement+f' := by\n  exact NonreversibleLogdet.{name} {args}\n\n'
challenge+='end NonreversibleLogdetChallenge\n'
solution+='end NonreversibleLogdetChallenge\n'
outputs={'Challenge.lean':challenge,'Solution.lean':solution,'comparator.json':json.dumps({'challenge_module':'NonreversibleLogdet.Challenge','solution_module':'NonreversibleLogdet.Solution','theorem_names':['NonreversibleLogdetChallenge.'+n for _,n,_ in specs],'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True},indent=2)+'\n'}
parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');parser.add_argument('--zip',action='store_true');args=parser.parse_args()
for name,text in outputs.items():
    path=out/name
    if args.check:
        if not path.exists() or path.read_text()!=text:raise SystemExit(f'out of sync: {path}')
    else:path.write_text(text)
if args.zip:
    archive=root.parent/'submission.zip'
    files=sorted(p for p in root.parent.rglob('*') if p.is_file() and not any(x in p.parts for x in ['.lake','__pycache__']) and p.suffix not in ['.aux','.log','.out','.zip','.olean','.ilean'] and p.name not in ['DetProbe.lean'])
    with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED) as z:
        for p in files:
            info=zipfile.ZipInfo(str(p.relative_to(root.parent)),date_time=(2026,11,29,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
            z.writestr(info,p.read_bytes())
    print(archive)
print('Challenge definitions and theorem statements match the source declarations.')
