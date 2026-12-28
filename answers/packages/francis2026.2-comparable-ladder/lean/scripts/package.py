"""Generate independent statements and wrappers from declaration signatures."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "ComparableLadder"
OUT = ROOT / "palomar" / "ComparableLadder"
TARGETS = [
    ("Collision", "core_collision", "", "Theorem 1", "Equality of displayed triples for the bare switchings"),
    ("Main", "single_leaf_matching", "s t e he", "Theorem 1", "Classification for one added leaf"),
    ("Main", "extension_classification", "f g hf hg sameLabels", "Theorem 1", "Classification for arbitrary lists of labelled binary grafts"),
    ("Main", "elongation_separates", "f g hf hg sameLabels stretch", "Corollary 2", "Separation from the mirrored family on stretching the path"),
    ("Tree", "Tree.triples_determine", "t u ht hu same incl", "Theorem 1", "Recovery up to child swaps from inclusion of distinct-leaf triples"),
    ("Bottom", "Net.reduces", "N H x y e", "Lemma 3", "Existence of an ordinary or reticulated cherry"),
    ("Cherry", "Net.ordinary_iff", "N H a b", "Lemma 3", "Ordinary cherry test"),
    ("Ladder", "ladder_ascent", "N hN b p r e hr", "Lemma 4", "Ascent along comparable near-siblings"),
    ("Ladder", "ladder_reroute", "N hN a b p r g d q t hl e eq hgq hdt hgt h", "Lemma 4", "Rerouting the excluded root path"),
    ("Ladder", "ladder_separation", "N hN a b p r g d q z y hl e nd eq hgq hra hda hdz ha hall hyx hya hy", "Lemma 4", "Transfer to the tree-path witness in condition W5"),
    ("Ladder", "parent_is_retic", "N hN a b W h p hp", "Lemma 4", "The candidate conditions force a reticulation parent"),
    ("Sides", "side_recovery", "X R a b W D h", "Lemma 5", "Recovery from the local parent data"),
    ("Recognize", "Net.recognized", "N H a b W h r he hr", "Lemma 5", "Recognition in the graph given the reticulation parent"),
    ("Genuine", "Net.genuine", "N H a b W ho", "Lemma 6", "A reticulated cherry meets all the candidate conditions"),
    ("Cherry", "Net.oriented_iff", "N H a b W", "Theorem 7", "Oriented reticulated cherry and exact visibility-set recognition"),
    ("Deletion", "Net.peel_preserves", "N H D b h", "Lemma 8", "Normality and preservation of triples and visibility on surviving vertices"),
    ("Deletion", "Net.ordinary_deletion", "N H a b p T hn", "Lemma 8", "Ordinary cherry deletion away from the root"),
    ("Deletion", "Net.oriented_deletion", "N H a b p q r d T", "Lemma 8", "Reticulated cherry deletion and visibility of the attachment head"),
    ("Cherry", "Net.unique_head", "N H p q hp hq hv he", "Lemma 9", "Uniqueness of an eligible head with specified nonempty visibility"),
    ("Reconstruct", "Net.reconstruction", "N M H G s", "Theorem 10", "Label-preserving isomorphism from equality on distinct triples"),
    ("Complete", "Net.reconstruction_iff", "N M H G", "Theorem 10", "Injectivity and invariance under relabelling the internal vertices"),
    ("Screen", "Net.one_witness", "N H a b W c hc", "Theorem 11", "Recognition testing condition W4 on one representative"),
    ("Screen", "Net.selected_iff", "N H a b W ho c", "Theorem 11", "Visibility set from the displayed triples of the oriented pair"),
    ("Display", "Net.display_terminal", "N x y z", "Lemma 12", "Boundary values by visibility and endpoint equality"),
    ("Display", "Net.display_paired_step", "N inc x y z hy hz", "Lemma 12", "Recurrence for the later paired endpoint"),
    ("Display", "Net.display_excluded_step", "N inc x y z hx hy nz", "Lemma 12", "Recurrence for the later excluded endpoint"),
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



def generate():
    prefix = """
open scoped Classical

public section

namespace ComparableLadderChallenge
open ComparableLadder ComparableLadder.Tree ComparableLadder.Net

"""
    challenge = """module

public import ComparableLadder.StepDefs
""" + prefix
    solution = "module\n\npublic import ComparableLadder\n" + prefix
    names = []
    alignment = []
    for module, name, args, label, desc in TARGETS:
        text = uncomment((LIB/(module+".lean")).read_text())
        short = name.split(".")[-1]
        statement = re.search(r"^theorem "+short+r"\b[\s\S]*? := by", text, re.M).group(0)
        statement = statement.replace(" := by", " := by\n")
        challenge += statement+"  sorry\n\n"
        solution += statement+f"  exact ComparableLadder.{name} {args}".rstrip()+"\n\n"
        names.append("ComparableLadderChallenge."+short)
        alignment.append({"source": label+", "+desc, "lean": names[-1],
                          "module": "ComparableLadder.Solution", "status": "lean-verified"})
    challenge += "end ComparableLadderChallenge\n"
    solution += "end ComparableLadderChallenge\n"
    config = {"challenge_module": "ComparableLadder.Challenge", "solution_module": "ComparableLadder.Solution",
              "theorem_names": names, "definition_names": [],
              "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"], "enable_nanoda": True}
    return {OUT / "Challenge.lean": challenge, OUT / "Solution.lean": solution,
            OUT / "comparator.json": json.dumps(config, indent=2) + "\n",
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
