"""Generate/check an independent Palomar Challenge and matching Solution.

Definitions are copied, with comments removed, from the proof sources.
Challenge imports Mathlib only. Source-level matching is not a kernel check.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "GallConsensus"
OUT = ROOT / "palomar" / "GallConsensus"
MODULES = ["Defs", "Amplification", "Anchor", "Bellman", "Quarnets", "Decomposition"]
TARGETS = [
    ("port_deletion_commutes", "word keep₁ keep₂", "Port deletion"),
    ("cycle_word_pruning", "word h", "Theorem 1, hybrid-port normal form"),
    ("path_word_pruning", "word h", "Theorem 1, absent-hybrid normal form"),
    ("quartet_types", "h o v total", "Theorem 1, taxon-quartet classification"),
    ("four_port_multiplicity", "a b c d", "Theorem 1, all attachment sizes"),
    ("cycle_charged_once", "o target h", "Theorem 2, three-port charge"),
    ("tree_charged_once", "o target h ht", "Theorem 2, four-port charge"),
    ("gall_route_eq", "rows xs hn h", "Theorem 2, actual quarnet objective"),
    ("exact_gall_consensus", "rows U h", "Theorem 2, exact optimality"),
    ("state_count", "U", "Theorem 2, subset count"),
    ("repairRank_lt", "m o a ho ha hne", "Lemma 3, repair rank range"),
    ("repairRank_injective", "m o a b ho ha hb hao hbo h", "Lemma 3, repair injection"),
    ("repair_pair_loss", "m o a b u v ho ha hb hao hbo hab", "Lemma 3, pairwise inequality"),
    ("rawDistance_eq_fullDistance", "K g r", "Lemma 4, actual taxon-count decomposition"),
    ("fullScore_expansion", "K g profile", "Lemma 4, full profile decomposition"),
    ("remainder_le", "K g profile", "Lemma 4, residual cap"),
    ("residualCap_lt_square", "m M", "Lemma 4, exact polynomial scale"),
    ("fullScore_threshold_iff", "g profile B", "Lemma 4, integer threshold"),
    ("taxon_quartet_reduction", "profile B", "Theorem 5, explicit Kemeny equivalence"),
]


def uncomment(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1; i += 2
            elif text.startswith("-/", i):
                depth -= 1; i += 2
            else:
                out.append("\n" if text[i] == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i]); i += 1
    return "".join(out)


def declarations():
    found = {}
    pattern = re.compile(r"^(?:(?:noncomputable|private|protected)\s+)*(def|abbrev|structure|inductive|instance|theorem)\s+([\w'.]+)", re.M)
    boundary = re.compile(r"^(?:(?:noncomputable|private|protected)\s+)*(?:def|abbrev|structure|inductive|instance|theorem)\s+|^(?:namespace|end|open|variable|set_option)\b", re.M)
    for module in MODULES:
        text = uncomment((LIB / (module + ".lean")).read_text())
        edges = [m.start() for m in boundary.finditer(text)] + [len(text)]
        for m in pattern.finditer(text):
            end = next(j for j in edges if j > m.start())
            found[m.group(2)] = {"kind": m.group(1), "module": module,
                                  "text": text[m.start():end].strip()}
    return found


def generate():
    data = declarations()
    # Definitions used by theorem statements. repaired/endpoint are proof
    # implementation functions and intentionally absent from this interface.
    definitions = [d["text"] for n, d in data.items()
                   if d["kind"] != "theorem" and d["module"] in ("Defs", "Quarnets", "Decomposition")]
    rows = next(i for i, text in enumerate(definitions) if text.startswith("inductive Row "))
    definitions.insert(rows, "variable {α : Type*} [DecidableEq α]")
    shared = "namespace GallConsensus\nopen Finset\n\n" + "\n\n".join(definitions) + "\n\nend GallConsensus\n"
    challenge = "import Mathlib\n\n-- Independent copied definitions; no proof-library import.\n" + shared
    solution = "import GallConsensus.Main\n"
    prefix = "\nnamespace GallConsensusChallenge\nopen GallConsensus Finset\nvariable {α : Type*} [DecidableEq α]\n\n"
    challenge += prefix; solution += prefix
    names = []
    alignment = []
    for name, args, source in TARGETS:
        d = data[name]
        statement = d["text"].split(":= by", 1)[0].strip()
        assert statement.startswith("theorem " + name), (name, statement)
        assert ":=" not in statement, name
        challenge += f"/-- {source}. -/\n{statement} := by\n  sorry\n\n"
        solution += f"/-- {source}. -/\n{statement} := by\n  exact GallConsensus.{name} {args}\n\n"
        names.append("GallConsensusChallenge." + name)
        alignment.append({"source": source, "lean": names[-1], "module": "GallConsensus.Solution",
                          "status": "lean-verified"})
    challenge += "end GallConsensusChallenge\n"; solution += "end GallConsensusChallenge\n"
    config = {"challenge_module": "GallConsensus.Challenge", "solution_module": "GallConsensus.Solution",
              "theorem_names": names, "definition_names": [],
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True}
    audit = "import GallConsensus.Main\n\n" + "\n".join("#print axioms GallConsensus." + n for n, d in data.items() if d["kind"] == "theorem" and not d["text"].startswith("private ")) + "\n"
    return {OUT / "Challenge.lean": challenge, OUT / "Solution.lean": solution,
            OUT / "comparator.json": json.dumps(config, indent=2) + "\n",
            ROOT / "scripts" / "Audit.lean": audit,
            OUT / "alignment.json": json.dumps(alignment, indent=2) + "\n"}


def main():
    p = argparse.ArgumentParser(); p.add_argument("--check", action="store_true"); args = p.parse_args()
    files = generate()
    if args.check:
        stale = [str(k.relative_to(ROOT)) for k,v in files.items() if not k.exists() or k.read_text() != v]
        if stale:
            raise SystemExit("Stale generated files: " + ", ".join(stale))
    else:
        for path, text in files.items():
            path.write_text(text)
    print(f"{len(TARGETS)} independent target statements {'match' if args.check else 'generated'}")


if __name__ == "__main__":
    main()
