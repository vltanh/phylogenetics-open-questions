#!/usr/bin/env python3
"""Exact source-signature/definition alignment. This is not Lean elaboration."""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/"lean"

def shared(text: str) -> str:
    begin="-- BEGIN SHARED DEFINITIONS"
    end="-- END SHARED DEFINITIONS"
    assert text.count(begin)==text.count(end)==1
    return text[text.index(begin):text.index(end)+len(end)]

def signature(text: str,name: str) -> str:
    match=re.search(r"(?m)^theorem "+re.escape(name)+r"\b([\s\S]*?) := by",text)
    assert match,name
    return re.sub(r"\s+"," ",match.group(0)[:-len(" := by")]).strip()

def main() -> None:
    defs=(LEAN/"ProjectedMeans/Defs.lean").read_text()
    challenge=(LEAN/"palomar/ProjectedMeans/Challenge.lean").read_text()
    solution=(LEAN/"palomar/ProjectedMeans/Solution.lean").read_text()
    assert shared(defs)==shared(challenge),"Shared definitions differ"
    assert "import ProjectedMeans" not in challenge,"Challenge imports solution library"
    alignment=json.loads((ROOT/"checks/alignment.json").read_text())
    for item in alignment:
        module=item["source_module"].replace(".","/")+".lean"
        source=(LEAN/module).read_text()
        name=item["theorem"]
        assert signature(source,name)==signature(challenge,name)==signature(solution,name),name
        assert "exact ProjectedMeans."+name in solution,name
    config=json.loads((LEAN/"palomar/ProjectedMeans/comparator.json").read_text())
    assert config["theorem_names"]==[i["challenge"] for i in alignment]
    # Strip comments before the admission scan, so commentary about proof holes
    # is not confused with an admission. No implementation module is excluded.
    ordinary=list((LEAN/"ProjectedMeans").glob("*.lean"))+[LEAN/"palomar/ProjectedMeans/Solution.lean"]
    for file in ordinary:
        text=re.sub(r"/\-[\s\S]*?\-/","",file.read_text())
        text=re.sub(r"--[^\n]*","",text)
        assert not re.search(r"\b(sorry|admit|axiom)\b",text),file
    assert len(re.findall(r"\bsorry\b",challenge))==len(alignment)
    manifest=json.loads((LEAN/"lake-manifest.json").read_text())
    mathlib=next(p for p in manifest["packages"] if p["name"]=="mathlib")
    assert mathlib["rev"]=="31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    print(f"PASS: {len(alignment)} exact library/Challenge/Solution signatures; shared definitions; no ordinary-source admissions; dependency pin.")
    print("SOURCE CHECK ONLY: Lean, Comparator, NanoDa and axiom audit were not executed.")

if __name__=="__main__":
    main()
