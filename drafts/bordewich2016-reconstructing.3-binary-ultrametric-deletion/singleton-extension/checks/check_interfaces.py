"""Static checks only; do not claim kernel verification."""
from pathlib import Path
import re,json,zipfile
ROOT=Path(__file__).resolve().parents[1]
src=(ROOT/'lean/SingletonObstructions.lean').read_text()
chall=(ROOT/'lean/palomar/Challenge.lean').read_text()
sol=(ROOT/'lean/palomar/Solution.lean').read_text()
conf=json.loads((ROOT/'lean/palomar/comparator.json').read_text())
names=['valid_remainder_iff_hits','hits_iff_no_forbidden_subset',
       'disjoint_packing_lower_bound']
assert len(conf['theorem_names'])==3
for name in names:
    m=re.search(r'(?m)^theorem '+re.escape(name)+r'\b',src)
    assert m,name
    sig=src[m.start():src.index(' := by',m.start())]
    assert sig in chall and sig in sol,name
    assert ('SingletonObstructionsChallenge.'+name) in conf['theorem_names']
for path in [ROOT/'lean/SingletonObstructions.lean',ROOT/'lean/palomar/Solution.lean']:
    t=re.sub(r'/\-.*?\-/', '',path.read_text(),flags=re.S)
    t=re.sub(r'--[^\n]*','',t)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',t),path
zip_path=ROOT/'palomar-submission.zip'
if zip_path.exists():
    with zipfile.ZipFile(zip_path) as z:
        assert z.testzip() is None
        assert 'singleton-extension/lean/palomar/Challenge.lean' in z.namelist()
print('Source signatures and admission scan passed; Lean NOT compiled.')
