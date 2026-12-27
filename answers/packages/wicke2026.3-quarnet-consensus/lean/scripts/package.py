"""Generate independent statements and wrappers from declaration signatures."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "GallConsensus"
OUT = ROOT / "palomar" / "GallConsensus"
TARGETS = [
    ("Quarnets", "port_deletion_commutes", "word keep₁ keep₂", "Theorem 1", "Port deletion"),
    ("Quarnets", "cycle_word_pruning", "word h", "Theorem 1", "hybrid-port normal form"),
    ("Quarnets", "path_word_pruning", "word h", "Theorem 1", "absent-hybrid normal form"),
    ("Quarnets", "quartet_types", "h o v total", "Theorem 1", "taxon-quartet classification"),
    ("Quarnets", "four_port_multiplicity", "a b c d", "Theorem 1", "all attachment sizes"),
    ("Quarnets", "cycle_charged_once", "o target h", "Theorem 2", "three-port charge"),
    ("Quarnets", "tree_charged_once", "o target h _ht", "Theorem 2", "four-port charge"),
    ("Quarnets", "gall_route_eq", "rows xs hn h", "Theorem 2", "actual quarnet objective"),
    ("Quarnets", "exact_gall_consensus", "rows U h", "Theorem 2", "exact optimality"),
    ("Bellman", "state_count", "U", "Theorem 2", "subset count"),
    ("Anchor", "repairRank_lt", "m o a ho ha hne", "Lemma 3", "repair rank range"),
    ("Anchor", "repairRank_injective", "m o a b ho ha hb hao hbo h", "Lemma 3", "repair injection"),
    ("Anchor", "repair_pair_loss", "m o a b u v ho ha hb hao hbo hab", "Lemma 3", "pairwise inequality"),
    ("Decomposition", "rawDistance_eq_fullDistance", "K g r", "Lemma 4", "actual taxon-count decomposition"),
    ("Amplification", "fullScore_expansion", "K g profile", "Lemma 4", "full profile decomposition"),
    ("Amplification", "remainder_le", "K g profile", "Lemma 4", "residual cap"),
    ("Amplification", "residualCap_lt_square", "m M", "Lemma 4", "exact polynomial scale"),
    ("Amplification", "fullScore_threshold_iff", "g profile B", "Lemma 4", "integer threshold"),
    ("Decomposition", "taxon_quartet_reduction", "profile B", "Theorem 5", "explicit Kemeny equivalence"),
    ("Charge", "hybrid_owner", "Q S H hq h", "Lemma 6", "Two selected hybrid descendants trigger the split at an eligible cluster."),
    ("Charge", "crossing_owner", "Q S H R b B hq hs h", "Lemma 6", "A chain charges a quartet when a small block reaches the second ordinary selection."),
    ("Charge", "ownership", "Q s t hq hs ht", "Lemma 6", "The number of views equals the eligibility indicator on each coherent state."),
    ("Charge", "unique_view", "X x t ht Q h", "Lemma 6", "A completed plan assigns one view to each quartet."),
    ("Sound", "local_shape", "Q s B hq hs h ho", "Lemma 6", "Each local charge specifies either a split or a marked cycle on the quartet."),
    ("Sound", "decoded_quartet", "X x t ht Q h", "Lemma 6", "Every complete plan produces a well-formed view of each quartet."),
    ("Optimal", "move_decreases", "s B h", "Theorem 7", "Both successor capacities strictly decrease."),
    ("Optimal", "score_take", "X C s B f r", "Theorem 7", "The plan score is the local charge plus the successor scores."),
    ("Optimal", "attain_piece", "X C n s hn", "Theorem 7", "With sufficient fuel the recurrence attains the least score on a piece."),
    ("Optimal", "exact_consensus", "X C hx", "Theorem 7", "Optimization over all root choices and plans attains the least total penalty."),
    ("Joint", "joint_consensus", "X C hx", "Theorem 7", "The winning view table has one valid entry per quartet and minimizes the sum of penalties among attainable tables."),
    ("Sound", "plurality_recovery", "X counts total x y t u ht hx hu hp", "Theorem 8", "A compatible strict plurality forces every optimal plan to recover each winning view."),
    ("Slices", "slice_ranking", "s", "Lemma 9", "Every projected slice admits a ranking with no more disagreements against any profile."),
    ("Slices", "slice_threshold", "profile B s h", "Theorem 10", "A slice sum within threshold gives a ranking within budget."),
    ("Slices", "general_threshold", "profile B D upper lower", "Theorem 10", "Admitting the fixed-gall scores and bounding each score by the slice sum gives exact threshold equivalence."),
    ("Support", "support_cost", "X C Q v m x t hq ht", "Theorem 11", "Supporting a view adds the specified cost precisely to plans that disagree."),
    ("Support", "conditional_optimum", "X C Q v B hx hq ha", "Theorem 11", "The modified optimum equals the best attainable cost for a specified view."),
    ("Support", "vote_threshold", "X C Q v d m hx hq hd", "Theorem 11", "The conditional gap is the least support needed to place a view in an optimum."),
    ("Outside", "outside_iff", "X C Q v k hq", "Theorem 11", "The outside path bound for a local charge is equivalent to attaining that view within budget."),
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

namespace GallConsensusChallenge
open GallConsensus Finset

variable {α : Type*} [DecidableEq α]

"""
    challenge = """module

public import GallConsensus.WordDefs
public import GallConsensus.TaxonDefs
public import GallConsensus.SliceDefs
""" + prefix
    solution = "module\n\npublic import GallConsensus.Main\n" + prefix
    names = []
    alignment = []
    for module, name, args, label, desc in TARGETS:
        text = uncomment((LIB/(module+".lean")).read_text())
        statement = re.search(r"^theorem "+name+r"\b[\s\S]*? := by", text, re.M).group(0)
        if name == "tree_charged_once":
            statement = statement.replace("_ht :", "ht :")
            args = args.replace("_ht", "ht")
        statement = statement.replace(" := by", " := by\n")
        challenge += statement+"  sorry\n\n"
        solution += statement+f"  exact GallConsensus.{name} {args}\n\n"
        names.append("GallConsensusChallenge."+name)
        alignment.append({"source": label+", "+desc, "lean": names[-1],
                          "module": "GallConsensus.Solution", "status": "lean-verified"})
    challenge += "end GallConsensusChallenge\n"
    solution += "end GallConsensusChallenge\n"
    config = {"challenge_module": "GallConsensus.Challenge", "solution_module": "GallConsensus.Solution",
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
