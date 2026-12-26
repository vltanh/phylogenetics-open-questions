#!/usr/bin/env python3
"""Generate/check independent Palomar sources from the reviewed canonical source."""
from pathlib import Path
import argparse, json, re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "Moments", "Stems", "Calibration"]

def body(name):
    text = (ROOT / "QuartetReplication" / f"{name}.lean").read_text()
    return text.split("namespace QuartetReplication\n", 1)[1].rsplit("end QuartetReplication", 1)[0].strip()

def targets():
    # One shared variable block is sufficient for all generated modules.
    texts = [body(name) for name in MODULES]
    texts = [re.sub(r"^variable .*\n", "", t, flags=re.M) for t in texts]
    alltext = "\n\n".join(texts)
    defs, rest = alltext.split("theorem energy_nonneg", 1)
    rest = "theorem energy_nonneg" + rest
    chunks = re.split(r"(?m)(?=^(?:omit [^\n]* in )?theorem )", rest)
    blocks = [b.strip() for b in chunks if b.strip()]
    # Comments between declarations are harmless and remain in Solution.
    names = [re.match(r"(?:omit [^\n]* in )?theorem (\w+)", b)[1] for b in blocks]
    headers = [b.split(" := by", 1)[0] for b in blocks]
    prefix = "module\n\npublic import Mathlib\n\n@[expose] public section\n\nopen scoped BigOperators\nopen Finset\n\nnamespace QuartetReplicationChallenge\n\n"
    prefix += defs.strip() + "\n\nvariable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]\n\n"
    suffix = "\n\nend QuartetReplicationChallenge\n"
    challenge = prefix + "\n\n".join(h + " := by\n  sorry" for h in headers) + suffix
    solution = prefix + "\n\n".join(blocks) + suffix
    config = {
        "challenge_module": "QuartetReplication.Challenge",
        "solution_module": "QuartetReplication.Solution",
        "theorem_names": ["QuartetReplicationChallenge." + n for n in names],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    return {"Challenge.lean": challenge, "Solution.lean": solution,
            "comparator.json": json.dumps(config, indent=2) + "\n"}, names

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--check", action="store_true");args=parser.parse_args()
    files,names=targets();out=ROOT/"palomar"/"QuartetReplication"
    for name,text in files.items():
        if args.check:
            assert (out/name).read_text()==text, f"Stale {name}"
        else:(out/name).write_text(text)
    assert len(files["Challenge.lean"].splitlines())<=1000
    assert len(files["Challenge.lean"].encode())<=100*1024
    assert not re.search(r"\b(sorry|admit|axiom)\b", files["Solution.lean"])
    print("Challenge and Solution statements match the canonical source.")
if __name__=="__main__":main()
