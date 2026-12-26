"""Source synchronization only; this is not Lean elaboration or kernel checking."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]


def headers(text):
    out = {}
    for m in re.finditer(r"(?m)^\s*theorem\s+([\w.]+)", text):
        stop = text.index(" :=", m.start())
        out[m.group(1)] = " ".join(text[m.start():stop].split())
    return out


def main():
    defs = (ROOT / "lean/WeightedLoss/Defs.lean").read_text()
    challenge = (ROOT / "lean/palomar/WeightedLoss/Challenge.lean").read_text()
    solution = (ROOT / "lean/palomar/WeightedLoss/Solution.lean").read_text()
    assert challenge.split("\n-- END CANONICAL DEFINITIONS", 1)[0] == defs
    assert re.findall(r"(?m)^(?:public )?import (.+)$", challenge) == ["Mathlib"]
    ch, sol = headers(challenge), headers(solution)
    assert ch == sol
    assert len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100*1024
    config = json.loads((ROOT / "lean/palomar/WeightedLoss/comparator.json").read_text())
    expected = ["WeightedLossChallenge." + x for x in ch]
    assert config["theorem_names"] == expected
    mapping = json.loads((ROOT / "checks/target-map.json").read_text())
    assert {x["target"] for x in mapping} == set(ch)
    for item in mapping:
        source = (ROOT / ("lean/WeightedLoss/"+item["module"]+".lean")).read_text()
        h = headers(source)[item["source"]]
        h = h.replace("theorem "+item["source"], "theorem "+item["target"], 1)
        assert h == ch[item["target"]]
    for p in (ROOT / "lean").rglob("*.lean"):
        text = p.read_text()
        assert text.startswith("module\n"), p
        assert "@[expose] public section" in text, p
        assert not re.search(r"(?m)^import ", text), p
        if p.name != "Challenge.lean":
            # Remove ordinary/block comments before checking proof admissions.
            stripped = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
            stripped = re.sub(r"--[^\n]*", "", stripped)
            assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", stripped), p
    print(f"PASS: {len(ch)} matching targets; exact copied definitions; public modules; no proof admissions")
    print("Lean compilation and kernel checking were not performed.")


if __name__ == "__main__":
    main()
