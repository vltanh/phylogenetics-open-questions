"""Regenerate or compare the statements exported to Comparator."""

import argparse
import json
import re
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
PROOF = LEAN / "TomCompletion"
OUTPUT = LEAN / "palomar" / "TomCompletion"
MAP = Path(__file__).with_name("target-map.json")


def args(stmt):
    s = stmt.strip()
    names = []
    while s[0] in "({[":
        d = {"(": ")", "{": "}", "[": "]"}[s[0]]
        lev = 1
        for i in range(1, len(s)):
            lev += (s[i] == s[0]) - (s[i] == d)
            if not lev:
                break
        if s[0] == "(":
            names.extend(s[1:i].split(":")[0].strip().split())
        s = s[i + 1 :].strip()
    assert s.startswith(":"), s
    return " ".join(names)


def check_model():
    model = {"Defs", "TripleDefs", "IntervalDefs", "WitnessDefs"}
    for module in model:
        text = (PROOF / (module + ".lean")).read_text()
        assert not re.search(r"^\s*(theorem|lemma|axiom)\s", text, re.MULTILINE)
        assert not re.search(r"\b(sorry|admit|native_decide)\b", text)
        for dependency in re.findall(r"^(?:public )?import (\S+)", text, re.MULTILINE):
            assert dependency.startswith("Mathlib.") or (
                dependency.startswith("TomCompletion.")
                and dependency.split(".")[1] in model
            )
    exports = json.loads(MAP.read_text())
    library = {
        (file.stem, name)
        for file in PROOF.glob("*.lean")
        for name in re.findall(
            r"^(?:theorem|lemma) (\w+)", file.read_text(), re.MULTILINE
        )
    }
    assert library == {(t["module"], t["source"]) for t in exports}


def signatures():
    check_model()
    for item in json.loads(MAP.read_text()):
        text = (PROOF / (item["module"] + ".lean")).read_text()
        src = item["source"]
        decl = re.search(r"^theorem " + re.escape(src) + r"\b", text, re.MULTILINE)
        sign = re.split(
            r" :=(?= by\b| Iff\.rfl| inf_idem|\n)", text[decl.end() :], maxsplit=1
        )[0].rstrip()
        mod = item["module"]
        binders = ""
        if mod in (
            "Order",
            "Metric",
            "Recovery",
            "Triple",
            "Parents",
            "Estimates",
        ) and ("V" in sign or "X" in sign):
            binders = " {V : Type*} [SemilatticeInf V]"
            if mod == "Estimates":
                binders += " [OrderBot V]"
            if "X" in sign and mod != "Order":
                binders += " {X : Set V}"
        if mod == "Endpoint" and "V" in sign:
            binders = " {V : Type*} [SemilatticeInf V] [Fintype V] [DecidableLE V]"
        if mod == "Size" and src in {
            "segment_eq",
            "segment_order",
            "segment_cover",
            "hull_parent",
            "hull_root_parent",
        }:
            binders = " {n : ℕ}"
        yield (
            item["target"],
            "theorem " + item["target"] + binders + sign + " := by",
            src,
        )


def generated():
    items = list(signatures())
    for which in ("Challenge", "Solution"):
        modules = (
            ["TripleDefs", "IntervalDefs", "WitnessDefs", "Mathlib.Order.Hom.Basic"]
            if which == "Challenge"
            else ["Estimates", "Quotient", "Size", "Endpoint"]
        )
        imports = "".join(
            "public import "
            + (m if m.startswith("Mathlib.") else "TomCompletion." + m)
            + "\n"
            for m in modules
        )
        code = (
            "module\n\n" + imports + "\n"
            "@[expose] public section\nnamespace TomCompletionChallenge\n"
            "open TomCompletion\n\n"
        )
        for name, signature, src in items:
            explicit = args(signature.split("theorem " + name, 1)[1])
            term = (
                "sorry"
                if which == "Challenge"
                else "exact TomCompletion." + src + (" " + explicit if explicit else "")
            )
            code += signature + "\n  " + term + "\n\n"
        yield OUTPUT / (which + ".lean"), code + "end TomCompletionChallenge\n"
    cfg = {
        "challenge_module": "TomCompletion.Challenge",
        "solution_module": "TomCompletion.Solution",
        "theorem_names": ["TomCompletionChallenge." + x for x, _, _ in items],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    yield OUTPUT / "comparator.json", json.dumps(cfg, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    for path, source in generated():
        if parser.parse_args().check:
            assert path.read_text() == source, path
        else:
            path.write_text(source)
