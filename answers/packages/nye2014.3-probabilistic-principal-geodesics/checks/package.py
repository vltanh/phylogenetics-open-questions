"""Generate independent Lean/Palomar target environment, audit sources and package deterministically."""
from pathlib import Path
import argparse, hashlib, json, re, zipfile
import yaml
ROOT=Path(__file__).resolve().parents[1]
CACHE_DIRS={'.git','.lake','__pycache__','.pytest_cache'}
MODULES=['Defs','Algebra','Potential','Product','Witness']
TARGETS=[]
for mod in MODULES[1:]:
    source=(ROOT/'lean'/'PrincipalLikelihood'/f'{mod}.lean').read_text()
    TARGETS+=re.findall(r'^theorem (\w+)\b',source,re.M)

def body(mod):
    s=(ROOT/'lean'/'PrincipalLikelihood'/f'{mod}.lean').read_text()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    s=s.replace('noncomputable section\n','',1).replace('namespace PrincipalLikelihood\n','',1)
    return s.rsplit('end PrincipalLikelihood',1)[0].strip()

def outputs():
    prefix='import Mathlib\n\nnoncomputable section\nnamespace PrincipalLikelihoodChallenge\n'
    header={}
    for mod in MODULES[1:]:
        for match in re.finditer(r'^theorem (\w+)\b([\s\S]*?) := by\n',body(mod),re.M):
            if match.group(1) in TARGETS:
                header[match.group(1)]=match.group(0).removesuffix('by\n')
    assert len(TARGETS)==len(set(TARGETS)), 'duplicate target names'
    assert set(header)==set(TARGETS),set(TARGETS)-set(header)
    ch=prefix+'section Definitions\n'+body('Defs')+'\nend Definitions\n\n'
    ch+='\n\n'.join(header[t]+'by\n  sorry' for t in TARGETS)
    ch+='\n\nend PrincipalLikelihoodChallenge\n'
    sol=prefix+'\n\n'.join('section '+m+'\n'+body(m)+'\nend '+m for m in MODULES)
    sol+='\n\nend PrincipalLikelihoodChallenge\n'
    config={"challenge_module":"PrincipalLikelihood.Challenge","solution_module":"PrincipalLikelihood.Solution",
            "theorem_names":['PrincipalLikelihoodChallenge.'+t for t in TARGETS],
            "definition_names":[],"permitted_axioms":['propext','Quot.sound','Classical.choice'],"enable_nanoda":True}
    audit='import PrincipalLikelihood\nimport PrincipalLikelihood.Solution\n\n'+'\n'.join('#print axioms PrincipalLikelihood.'+t for t in TARGETS)+'\n'
    return {'lean/palomar/PrincipalLikelihood/Challenge.lean':ch,
            'lean/palomar/PrincipalLikelihood/Solution.lean':sol,
            'lean/palomar/PrincipalLikelihood/comparator.json':json.dumps(config,indent=2)+'\n',
            'lean/scripts/Audit.lean':audit}

def metadata():
    d={
     'version':'v0.4',
     'project':{'name':'Normalized probabilistic principal geodesics on metric spiders',
         'description':'Partial answer to nye2014.3. The manuscript gives a normalized finite metric-spider likelihood and independent-product rank selection. Lean verifies 31 algebraic and conditional targets.',
         'authors':['The-Anh Vu-Le'],'license':'Apache-2.0','responsible_maintainers':['The-Anh Vu-Le']},
     'sources':[
       {'title':'A normalized probabilistic model for principal geodesics in branching tree space','authors':['The-Anh Vu-Le'],'type':'original-proof','location':'docs/paper.tex','relationship':'other','note':'AI-assisted original research draft; not peer-reviewed or source-author-endorsed.'},
       {'title':'An algorithm for constructing principal geodesics in phylogenetic treespace','authors':['Tom M. W. Nye'],'id':'doi:10.1109/TCBB.2014.2309599','type':'article','location':'Section 4.2','relationship':'background','author_endorsement':'not-contacted'},
       {'title':'Principal components analysis in the space of phylogenetic trees','authors':['Tom M. W. Nye'],'id':'doi:10.1214/11-AOS915','type':'article','relationship':'background','author_endorsement':'not-contacted'},
       {'title':'Maximum likelihood estimation of log-concave densities on tree space','authors':['Yuki Takazawa','Tomonari Sei'],'id':'doi:10.1007/s11222-024-10400-0','type':'article','relationship':'background','author_endorsement':'not-contacted'},
       {'title':'Brownian motion, bridges and Bayesian inference in phylogenetic tree space','authors':['William M. Woodman','Tom M. W. Nye'],'id':'arxiv:2506.22135','type':'preprint','location':'Section 3','relationship':'background','author_endorsement':'not-contacted'}],
     'classification':{'arxiv':['math.ST','q-bio.PE'],'msc2020':['62H25','62F12','92D15']},
     'automation':{'methods':[{'method':'agent','models':['GPT-6'],'framework':'ChatGPT','tool_setup':'Exact rational algebra, independent SciPy optimizers, Gaussian-ray quadrature, matching Lean signatures, Lake build, axiom replay and Comparator with Lean’s default kernel.'}],'notes':'AI-assisted partial formalization with an independently checked research manuscript.'},
     'review':{'status':'self-assessed','reviewers':['OpenAI GPT-6 source review'],'notes':'All 31 analytic targets passed the pinned kernel build and axiom audit. Comparator passed with Lean’s default kernel. NanoDa was unavailable locally.'},
     'status':{'scope':'Exact finite spider model likelihood algebra, mixture-weight inequalities, information positivity, pair decision and product-gain interfaces. Measure normalization, derivative calculus, full MLE consistency/CLT, quotient topology and arbitrary-rank selection remain paper bridges.','sorry_count':0,'sorry_in_definitions':0,'axioms':[]},
     'fidelity':{'divergences':'The probabilistic model uses known lambda>gamma>0 and a finite metric spider. Lean proves literal coordinate algebra and conditional optimizer interfaces; Gaussian integrals, metric-quotient geometry and iid statistics remain at the manuscript level.'},
     'alignment':{'namespace':'PrincipalLikelihoodChallenge','statements':[
       {'source':'docs/paper.tex; docs/FORMAL_SCOPE.md',
        'lean':'PrincipalLikelihoodChallenge.'+t,'module':'PrincipalLikelihood.Solution',
        'status':'kernel-checked','note':'Literal target; review the paper-level bridges.'}
       for t in TARGETS]}
    }
    return yaml.safe_dump(d,sort_keys=False,allow_unicode=True,width=110)

def verify():
    expected=outputs()
    expected['lean/palomar/PrincipalLikelihood/formalization.yaml']=metadata()
    for path,content in expected.items():
        assert (ROOT/path).read_text()==content,path
    for p in (ROOT/'lean').rglob('*.lean'):
        if p.name=='Challenge.lean' or CACHE_DIRS.intersection(p.relative_to(ROOT).parts):continue
        assert not re.search(r'^\s*(axiom|unsafe)\b|\b(sorry|admit|sorryAx|native_decide)\b',p.read_text(),re.M),p
    cfg=json.loads((ROOT/'lean/palomar/PrincipalLikelihood/comparator.json').read_text())
    assert len(cfg['theorem_names'])==len(TARGETS)
    meta=yaml.safe_load((ROOT/'lean/palomar/PrincipalLikelihood/formalization.yaml').read_text())
    assert meta['version']=='v0.4' and len(meta['alignment']['statements'])==len(TARGETS)
    manifest=json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['packages'][0]['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (ROOT/'lean/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
    assert 'Status: Partial' in (ROOT/'docs/paper.tex').read_text()
    print(f'Static: {len(TARGETS)} public theorem targets; independent definitions; no Solution holes; metadata/pins match.')

def bundle():
    excluded={'.aux','.log','.out','.toc','.pyc'}
    paths=sorted(p for p in ROOT.rglob('*') if p.is_file() and p.suffix not in excluded
                 and not CACHE_DIRS.intersection(p.relative_to(ROOT).parts) and p.name not in {'submission.zip','SHA256SUMS','ARCHIVE_SHA256'})
    (ROOT/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in paths))
    paths.append(ROOT/'SHA256SUMS')
    with zipfile.ZipFile(ROOT/'submission.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in paths:
            zi=zipfile.ZipInfo(p.relative_to(ROOT).as_posix(),date_time=(1980,1,1,0,0,0))
            zi.compress_type=zipfile.ZIP_DEFLATED
            zi.external_attr=0o100644<<16
            z.writestr(zi,p.read_bytes())
    sha=hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
    (ROOT/'ARCHIVE_SHA256').write_text(sha+'  submission.zip\n')
    print('Archive SHA256:',sha)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');ap.add_argument('--bundle',action='store_true');args=ap.parse_args()
    if not args.check:
        for name,contents in {**outputs(),'lean/palomar/PrincipalLikelihood/formalization.yaml':metadata()}.items():
            p=ROOT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(contents)
    verify()
    if args.bundle:bundle()
