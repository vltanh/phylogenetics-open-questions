#!/usr/bin/env python3
"""Static interface/metadata check; deliberately not a Lean kernel verification."""
from pathlib import Path
import json,re
try:
    import yaml
except ImportError:
    yaml=None
P=Path(__file__).resolve().parents[1]
defs=(P/"SixCycle/Defs.lean").read_text()
main=(P/"SixCycle/Main.lean").read_text()
chal=(P/"palomar/SixCycle/Challenge.lean").read_text()
sol=(P/"palomar/SixCycle/Solution.lean").read_text()
cmp=json.loads((P/"palomar/SixCycle/comparator.json").read_text())
a,b="-- BEGIN SIX-CYCLE DEFINITIONS","-- END SIX-CYCLE DEFINITIONS"
assert defs[defs.index(a):defs.index(b)+len(b)]==chal[chal.index(a):chal.index(b)+len(b)]
assert re.findall(r"^import (.*)$",chal,re.M)==["Mathlib"]
def statements(s):
    return {name:body.strip() for name,body in
        re.findall(r"(?m)^theorem\s+(\w+)\s+([\s\S]*?)\s*:= by",s)}
pm,pc,ps=statements(main),statements(chal),statements(sol)
names=[x.split(".")[-1] for x in cmp["theorem_names"]]
assert len(names)==len(set(names))==14
assert set(names)==set(pm)==set(pc)==set(ps)
for n in names: assert pm[n]==pc[n]==ps[n],n
for p in [P/"SixCycle/Defs.lean",P/"SixCycle/Main.lean",P/"palomar/SixCycle/Solution.lean"]:
    c=re.sub(r"/-.*?-/", "",p.read_text(), flags=re.S)
    c=re.sub(r"--.*", "",c)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",c),p
assert len(re.findall(r"\bsorry\b",chal))==len(names)
assert "SixCycle.Challenge" in (P/"lakefile.toml").read_text()
assert yaml is not None, "Install PyYAML for metadata schema-independent parse"
m=yaml.safe_load((P/"palomar/SixCycle/formalization.yaml").read_text())
assert m["version"]=="v0.4" and m["status"]["sorry_count"]==0
assert {row["lean"].split(".")[-1] for row in m["alignment"]["statements"]}==set(names)
print(f"PASS: {len(names)} source-identical SixCycle targets, shared definitions, no implementation admissions, v0.4 metadata parsed. Lean not compiled.")
