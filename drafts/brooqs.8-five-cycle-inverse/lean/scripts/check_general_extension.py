#!/usr/bin/env python3
"""Static general-cycle target alignment, admission scan and YAML check; no Lean run."""
import re,json
from pathlib import Path
try:
 import yaml
except ImportError:
 yaml=None
root=Path(__file__).resolve().parents[1]
defs=(root/"GeneralCycle/Defs.lean").read_text()
main=(root/"GeneralCycle/Main.lean").read_text()
challenge=(root/"palomar/GeneralCycle/Challenge.lean").read_text()
solution=(root/"palomar/GeneralCycle/Solution.lean").read_text()
cfg=json.loads((root/"palomar/GeneralCycle/comparator.json").read_text())
start,end="-- BEGIN GENERAL-CYCLE DEFINITIONS","-- END GENERAL-CYCLE DEFINITIONS"
assert defs[defs.index(start):defs.index(end)+len(end)]==challenge[challenge.index(start):challenge.index(end)+len(end)]
assert re.findall(r"^import (.+)$",challenge,re.M)==["Mathlib"]
def headers(s):
 return dict(re.findall(r"(?m)^theorem (\w+) ([\s\S]*?) := by",s))
a,b,c=headers(main),headers(challenge),headers(solution)
names=[x.split(".")[-1] for x in cfg["theorem_names"]]
assert len(set(names))==len(names)==14
assert set(names)==set(a)==set(b)==set(c)
assert all(a[n]==b[n]==c[n] for n in names)
for path in [root/"GeneralCycle/Defs.lean",root/"GeneralCycle/Main.lean",root/"palomar/GeneralCycle/Solution.lean"]:
 s=path.read_text()
 s=re.sub(r"/-.*?-/", "",s,flags=re.S)
 s=re.sub(r"--[^\n]*","",s)
 assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b",s),str(path)
assert len(re.findall(r"\bsorry\b",challenge))==len(names)
assert yaml is not None,"Install PyYAML"
metadata=yaml.safe_load((root/"palomar/GeneralCycle/formalization.yaml").read_text())
assert metadata["version"]=="v0.4" and metadata["status"]["sorry_count"]==0
assert {x["lean"].split(".")[-1] for x in metadata["alignment"]["statements"]}==set(names)
print(f"PASS: {len(names)} literal GeneralCycle targets, source admission scan, parsed v0.4 metadata. Lean not compiled.")
