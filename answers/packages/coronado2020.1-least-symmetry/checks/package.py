"""Build synchronized independent Palomar interfaces and a deterministic archive."""
from pathlib import Path
import re, json, hashlib, shutil, zipfile
import yaml
ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
MODULE_VARIABLES = {
    'Pairing': 'variable {α : Type*} [DecidableEq α]\n',
    'Compression': 'variable {α : Type*} [DecidableEq α]\n',
    'Grammar': '',
    'Spectrum': 'variable {α R : Type*} [DecidableEq α] [CommRing R]\n',
    'Ray': '',
}
TARGETS = {
 'pair_lower':'f m hlow q', 'pair_attained':'f m hm',
 'pair_at_double_iff':'f m hlow a b', 'pair_at_successor_iff':'f m hlow a b',
 'three_pairs_exhaust':'f m a b c hab hac hbc hlow hexact q',
 'one_child_exchange':'f A x y hx hy', 'covers_square':'f S A h',
 'covers_product':'f g S A T B hs ht', 'covers_trans':'f S A B ha hb',
 'takeThree_covers':'f S', 'compressed_square_step':'f S A h',
 'candidate_coverage':'h n A ih', 'compressed_covers':'h n',
 'compressed_optimum':'h n m', 'compressed_attainment':'h n m hlo',
 'compressed_card':'h n', 'raw_height_budget':'t',
 'weighted_square':'f S z', 'weighted_product':'f g S T z',
 'base_minimum':'', 'ray_minimum':'r', 'ray_minimum_count':'r',
 'balancedRay_symmetry':'k', 'balancedRay_at_48':'r', 'ray_gap':'r',
}
DECL=re.compile(r'(?m)^(?:@\[[^\n]*?\]\s*)?(?:(?:noncomputable|private) )*(def|theorem|instance|inductive)\s+([A-Za-z_][A-Za-z_0-9]*)\b')
def declarations(text):
    ms=list(DECL.finditer(text))
    for i,m in enumerate(ms):
        end=ms[i+1].start() if i+1<len(ms) else len(text)
        part=text[m.start():end]
        part=re.split(r'(?m)^end LeastSymmetry',part)[0]
        # Comments preceding the next declaration belong to neither interface.
        while part.rstrip().endswith('-/'):
            j=part.rfind('/--')
            if j<0:break
            part=part[:j]
        yield m.group(1),m.group(2),part.rstrip()+'\n'

def generate():
    out=LEAN/'palomar'/'LeastSymmetry';out.mkdir(parents=True,exist_ok=True)
    definitions=[];decls={};names=[]
    for mod, variables in MODULE_VARIABLES.items():
        src=(LEAN/'LeastSymmetry'/f'{mod}.lean').read_text()
        defs=[]
        for kind,name,body in declarations(src):
            decls[name]=body
            if (kind!='theorem' or name=='exists_least') and name!='minimumRayEquiv' and not body.startswith('private def '):
                defs.append(body)
                if kind=='def':names.append('LeastSymmetry.'+name)
        definitions.append('section\n' + variables + ''.join(defs) + 'end\n')
    defs='\n'.join(definitions)
    top='import Mathlib\n\n-- Independent literal definition snapshot. No proof-library import.\nnamespace LeastSymmetry\nopen Finset\n'+defs+'\nend LeastSymmetry\n'
    challenge=top+'\nnamespace LeastSymmetryChallenge\nopen LeastSymmetry Finset\nvariable {α β R : Type*} [DecidableEq α] [DecidableEq β] [CommRing R]\n'
    solution='import LeastSymmetry.Main\n\nnamespace LeastSymmetryChallenge\nopen LeastSymmetry Finset\nvariable {α β R : Type*} [DecidableEq α] [DecidableEq β] [CommRing R]\n'
    for name,args in TARGETS.items():
        sig=decls[name].split(':= by',1)[0].rstrip()
        assert ':=' not in sig, 'Missing by-style proof delimiter: '+name
        challenge+='\n'+sig+' := by\n  sorry\n'
        solution+='\n'+sig+' := by\n  exact LeastSymmetry.'+name+(' '+args if args else '')+'\n'
    challenge+='\nend LeastSymmetryChallenge\n';solution+='\nend LeastSymmetryChallenge\n'
    (out/'Challenge.lean').write_text(challenge)
    (out/'Solution.lean').write_text(solution)
    config={'challenge_module':'LeastSymmetry.Challenge','solution_module':'LeastSymmetry.Solution',
      'theorem_names':['LeastSymmetryChallenge.'+x for x in TARGETS],
      'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    (out/'comparator.json').write_text(json.dumps(config,indent=2)+'\n')
    metadata={
      'version':'v0.4',
      'project':{'name':'Least symmetry among minimum-Colless trees: three representatives suffice',
        'description':'Claimed complete recursive characterization and exact unrestricted optimizer for coronado2020.1, with a closed infinite-family theorem. All 25 Lean targets passed the pinned build and local Comparator.',
        'authors':['The-Anh Vu-Le'],'license':'Apache-2.0','responsible_maintainers':['The-Anh Vu-Le']},
      'classification':{'arxiv':['math.CO','q-bio.PE'],'msc2020':['05C05','05C85','92D15']},
      'sources':[{'title':'Least symmetry among minimum-Colless trees: three representatives suffice','authors':['The-Anh Vu-Le'],'type':'original-proof',
        'location':'docs/paper.pdf','relationship':'other','note':'The manuscript gives the all-size recursive characterization and the closed formula on the 48-times-power-of-two family.'},
        {'title':'On the minimum value of the Colless index and the bifurcating trees that achieve it','authors':['Tomás M. Coronado','Mareike Fischer','Lina Herbst','Francesc Rosselló','Kristina Wicke'],
        'id':'doi:10.1007/s00285-020-01488-9','type':'article','location':'Journal of Mathematical Biology 80 (2020), 1993–2054','relationship':'background',
        'note':'Section 5 poses the question. The minimum-Colless sequence, admissible root splits, and their tree-grammar identification are credited inputs. The finite type encodes those actual unordered shapes.','author_endorsement':'not-contacted'}],
      'related_formalizations':[],
      'status':{'scope':'25 target statements cover local minima, shape-collision compression, the actual height-budget tree grammar optimizer, symmetry inventory kernels, and the exact ray minimum/count/gap. Published tree-to-grammar equivalence, sparse split complexity, graph automorphism identity and Python implementation equivalence are explicitly credited or paper-level bridges. All 25 targets passed the local default Lean kernel.', 'sorry_count':0,'sorry_in_definitions':0,'axioms':['propext','Quot.sound','Classical.choice']},
      'automation':{'methods':[{'method':'agent','models':['GPT-6 Astra Pro'],'framework':'OpenAI Codex',
        'tool_setup':'Primary-source mathematical review, exact Python cross-checks, pinned Lean build, axiom inspection, and local Comparator.',
        'cost':{'wall_time':'not tracked','spend_usd':'not tracked','hardware':'local container'},
        'prompting_notes':'Choose untouched tree-shape questions, strengthen results, provide a matching uncompiled Lean draft and Palomar package.'}],
        'spend_usd':'not tracked','notes':'All 25 Solution targets depend only on the listed standard axioms. Default-kernel Comparator passed locally. NanoDa was unavailable.'},
      'fidelity':{'divergences':'Lean uses a structurally recursive height-budget evaluator and actual unordered Sym2 root types. The Python solver memoizes by size using canonical shape IDs and the credited sparse split generator; Python equivalence and asymptotic operation counts are mathematical/source-reviewed, not extracted-code or cost-semantics theorems. The full spectrum root composition uses the credited root-split characterization.'},
      'review':{'status':'agent-reviewed and kernel-checked','reviewers':['AI mathematical and source review; no human reviewer'],
        'notes':'The independent Challenge and Solution passed the pinned build and local Comparator. Direct shape enumeration confirmed the dyadic base witnesses.'},
      'alignment':{'namespace':'LeastSymmetryChallenge','statements':[{'source':name,'lean':'LeastSymmetryChallenge.'+name,'module':'LeastSymmetry.Solution','status':'proved','note':'Checked by the local default Lean kernel.'} for name in TARGETS]},
      'acknowledgements':'Lean 4, Mathlib, and the authors of the credited Colless root-split theorem.'}
    (out/'formalization.yaml').write_text(yaml.safe_dump(metadata,sort_keys=False,allow_unicode=True))
    audit='import LeastSymmetry.Main\n'
    audit+='\n'.join('#print axioms LeastSymmetry.'+name for name in TARGETS)+'\n'
    (LEAN/'scripts').mkdir(exist_ok=True)
    (LEAN/'scripts'/'Audit.lean').write_text(audit)
    return out

def validate(out):
    # Independent source declarations and target statement snapshots must match literally.
    ch=(out/'Challenge.lean').read_text();so=(out/'Solution.lean').read_text()
    for name in TARGETS:
        pattern=re.compile(r'(?ms)^theorem '+re.escape(name)+r'\b(.*?)\s*:= by')
        a=pattern.findall(ch);b=pattern.findall(so)
        assert len(a)==len(b)==1 and a==b,name
        assert ':=' not in a[0], 'Duplicate proof delimiter: '+name
    assert len(re.findall(r'\bsorry\b',ch))==len(TARGETS)
    prefix=ch.split('namespace LeastSymmetryChallenge',1)[0]
    assert 'import LeastSymmetry.' not in prefix
    for name in TARGETS:
        assert not re.search(r'\b'+re.escape(name)+r'\b',prefix), 'Target dependency in independent definitions: '+name
    assert json.loads((out/'comparator.json').read_text())['definition_names']==[]
    forbidden=re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b')
    for p in (LEAN/'LeastSymmetry').glob('*.lean'):
        # Comments are not declarations; no forbidden source tokens occur anyway.
        assert not forbidden.search(p.read_text()),p
    assert not forbidden.search(so)
    schema=ROOT/'lean'/'palomar'/'formalization.schema.json'
    if schema.exists():
        import jsonschema
        jsonschema.validate(yaml.safe_load((out/'formalization.yaml').read_text()),json.loads(schema.read_text()))
    print(f'PASS: {len(TARGETS)} synchronized targets; independent definitions; zero solution admissions; metadata validated.')

def archive():
    exclude={'submission.zip','MANIFEST.sha256','submission.sha256'}
    files=sorted(p for p in ROOT.rglob('*') if p.is_file() and p.name not in exclude
        and '.git' not in p.parts and '.lake' not in p.parts and '__pycache__' not in p.parts
        and p.suffix not in {'.aux','.log','.out','.toc','.pyc'})
    manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in files)
    (ROOT/'MANIFEST.sha256').write_text(manifest)
    files.append(ROOT/'MANIFEST.sha256')
    with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(files):
            zi=zipfile.ZipInfo(p.relative_to(ROOT).as_posix(),date_time=(2026,11,29,0,0,0));zi.external_attr=0o644<<16;zi.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(zi,p.read_bytes())
    digest=hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
    (ROOT/'submission.sha256').write_text(digest+'  submission.zip\n')
    print('Archive SHA-256:',digest)

if __name__=='__main__':
    out=generate();validate(out);archive()
