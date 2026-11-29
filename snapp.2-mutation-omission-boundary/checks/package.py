#!/usr/bin/env python3
"""Generate exact standalone Challenge/Solution sources and submission ZIP."""
from pathlib import Path
import json,re,hashlib,zipfile
root=Path(__file__).resolve().parents[1]
defs=(root/'lean/SnappBoundary/Defs.lean').read_text()
main=(root/'lean/SnappBoundary/Main.lean').read_text()
body=main.split('namespace SnappBoundary\n',1)[1].rsplit('end SnappBoundary',1)[0]
standalone_defs=defs.replace('SnappBoundary','SnappBoundaryChallenge')
solution=standalone_defs+'\nnamespace SnappBoundaryChallenge\n'+body+'end SnappBoundaryChallenge\n'
statements=[]
for m in re.finditer(r'^theorem (\w+)',body,re.M):
    tail=body[m.start():]
    statements.append(tail.split(':= by',1)[0]+':= by\n  sorry\n')
challenge=standalone_defs+'\nnamespace SnappBoundaryChallenge\n\n'+'\n'.join(statements)+'\nend SnappBoundaryChallenge\n'
pdir=root/'lean/palomar/SnappBoundary'
(pdir/'Solution.lean').write_text(solution)
(pdir/'Challenge.lean').write_text(challenge)
names=re.findall(r'^theorem (\w+)',main,re.M)
conf={'challenge_module':'SnappBoundary.Challenge','solution_module':'SnappBoundary.Solution',
      'theorem_names':['SnappBoundaryChallenge.'+n for n in names],
      'definition_names':[], 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
      'enable_nanoda':True}
(pdir/'comparator.json').write_text(json.dumps(conf,indent=2)+'\n')
(root/'lean/scripts/Audit.lean').write_text('import SnappBoundary.Solution\n'+''.join('#print axioms SnappBoundaryChallenge.'+n+'\n' for n in names))
# Only source deliverables: archive is reproducible and does not include itself.
files=sorted(p for p in root.rglob('*') if p.is_file() and p.name not in {'submission.zip','SHA256SUMS'} and not any(part in {'.git','.lake','__pycache__'} for part in p.parts) and not p.name.endswith(('.aux','.log','.out','.toc','.pyc')))
archive=root/'submission.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED) as z:
    for p in files:
        zi=zipfile.ZipInfo(p.relative_to(root).as_posix(),date_time=(2026,11,29,0,0,0))
        zi.compress_type=zipfile.ZIP_DEFLATED
        zi.external_attr=0o644<<16
        z.writestr(zi,p.read_bytes())
(root/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(root).as_posix()+'\n' for p in files+[archive]))
print('Generated',len(names),'matching theorem targets and',len(files),'archive members')
