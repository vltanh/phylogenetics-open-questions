#!/usr/bin/env python3
"""Generate/check Palomar statements with shared, theorem-free canonical definitions."""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    "Rank": ["pairRankMass_eq_weight", "pairRankWeight_sum"],
    "Quantile": ["supercritical_cdf_inverse", "critical_cdf_inverse", "supercritical_laplace_kernel", "yule_quantile"],
    "Waiting": ["conditional_dissimilarity_formula"],
    "Main": ["supercritical_asd_formula", "critical_asd_formula"],
    "Monotonicity": ["quantile_integral_representation", "asd_monotone_extinction"],
    "Strict": ["asd_strict_extinction", "extinction_identifiable"],
    "KernelQuadrature": ["laplace_grid_enclosure", "asd_grid_enclosure"],
    "BetaGrid": ["rank_beta_cell_formula", "uniform_rank_bin_formula"],
    "GridRate": ["laplaceGridBound_le", "asd_grid_width_rate"],
}
PROOF_ARGUMENTS = {
    "pairRankMass_eq_weight": "hk hkn",
    "pairRankWeight_sum": "hn",
    "supercritical_cdf_inverse": "hb hd hu",
    "critical_cdf_inverse": "hb hu",
    "supercritical_laplace_kernel": "hb hd hu",
    "yule_quantile": "hb hu",
    "conditional_dissimilarity_formula": "hN hs divergence",
    "supercritical_asd_formula": "hn hb hd hN hs",
    "critical_asd_formula": "hn hb hN hs",
    "quantile_integral_representation": "hb hd hu",
    "asd_monotone_extinction": "hn hb h12 h2 hN hs",
    "asd_strict_extinction": "hn hb h12 h2 hN hs",
    "extinction_identifiable": "hn hb h1 h2 hN hs heq",
    "laplace_grid_enclosure": "(n := n) (m := m) (birth := birth) (death := death) (s := s) hm hb hd hs",
    "asd_grid_enclosure": "(n := n) (m := m) (birth := birth) (death := death) (N := N) (s := s) hn hm hb hd hN hs",
    "rank_beta_cell_formula": "(n := n) (k := k) (a := a) (b := b) hk ha hab hb",
    "uniform_rank_bin_formula": "(n := n) (k := k) (m := m) (i := i) hk hm hi",
    "laplaceGridBound_le": "(n := n) (m := m) hn hm",
    "asd_grid_width_rate": "(n := n) (m := m) (birth := birth) (death := death) (N := N) (s := s) hn hm hb hd hN hs",
}


def render():
    # The Challenge imports exactly the same definition objects as the proof
    # modules, avoiding structural mismatches from re-elaboration. The local
    # dependency closure is checked below and may contain no result declarations.
    check_definition_modules()
    namespace = ("namespace BirthDeathDiversityChallenge\nopen BirthDeathDiversity\n"
                 "open MeasureTheory ProbabilityTheory Set Finset\nopen scoped BigOperators\n\n")
    challenge = ("module\n\npublic import BirthDeathDiversity.KernelQuadratureDefs\n"
                 "public import BirthDeathDiversity.BetaGridDefs\n\n"
                 "@[expose] public section\n\n" + namespace)
    solution = ("module\n\npublic import BirthDeathDiversity.Strict\n"
                "public import BirthDeathDiversity.GridRate\n\n"
                "@[expose] public section\n\n" + namespace)
    for module, names in TARGETS.items():
        source = (ROOT / f"BirthDeathDiversity/{module}.lean").read_text()
        for name in names:
            match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", source, re.M)
            if not match:
                raise ValueError(f"Cannot find theorem {name}")
            signature = match.group()
            challenge += signature + "\n  sorry\n\n"
            proof = f"exact BirthDeathDiversity.{name} {PROOF_ARGUMENTS[name]}".rstrip()
            solution += signature + f"\n  {proof}\n\n"
    challenge += "end BirthDeathDiversityChallenge\n"
    solution += "end BirthDeathDiversityChallenge\n"
    return {"Challenge.lean": challenge, "Solution.lean": solution}


def check_definition_modules():
    """Keep the shared local dependency closure independent of mathematical proofs."""
    expected = {
        "RankDefs": set(),
        "AnalyticDefs": {"RankDefs"},
        "QuadratureDefs": set(),
        "KernelQuadratureDefs": {"QuadratureDefs", "AnalyticDefs"},
        "BetaGridDefs": {"AnalyticDefs"},
    }
    for module, dependencies in expected.items():
        source = strip_comments((ROOT / f"BirthDeathDiversity/{module}.lean").read_text())
        forbidden = re.search(r"\b(?:sorry|admit|axiom|opaque|theorem|lemma)\b", source)
        if forbidden:
            raise ValueError(f"Forbidden token {forbidden.group()} in canonical definition module {module}")
        imports = set(re.findall(r"^\s*(?:public\s+)?import BirthDeathDiversity\.(\w+)\s*$",
                                 source, re.M))
        if imports != dependencies:
            raise ValueError(f"Unexpected local imports in {module}: {sorted(imports)}")


def strip_comments(source):
    """Remove Lean line comments and nested block comments, retaining line breaks."""
    out = []
    i = 0
    depth = 0
    line_comment = False
    in_string = False
    escaped = False
    while i < len(source):
        pair = source[i:i+2]
        ch = source[i]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif line_comment:
            out.append("\n" if ch == "\n" else " ")
            line_comment = ch != "\n"
            i += 1
        elif in_string:
            out.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            i += 1
        elif pair == "/-":
            out.append(" ")
            depth = 1
            i += 2
        elif pair == "--":
            out.append(" ")
            line_comment = True
            i += 2
        else:
            out.append(ch)
            in_string = ch == '"'
            i += 1
    if depth:
        raise ValueError("Unterminated Lean block comment")
    return "".join(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    dest = ROOT / "palomar/BirthDeathDiversity"
    for name, text in render().items():
        path = dest / name
        if args.check:
            if not path.exists() or path.read_text() != text:
                raise SystemExit(f"Out of sync: {path}")
        else:
            path.write_text(text)
    print("Palomar theorem statements match; shared definitions have a proof-independent local dependency closure.")


if __name__ == "__main__":
    main()
