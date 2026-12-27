#!/usr/bin/env python3
"""Generate and check literal independent Palomar definitions and statements."""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NS = "RarefactionSpectrum"
TARGETS = [
    ("Sampling", "expected_rooted", "U E A length hA m hm", "Proposition 1: rooted formula"),
    ("Sampling", "expected_unrooted", "U E A length hA m hm0 hm", "Proposition 1: unrooted formula"),
    ("Sampling", "rooted_sample_spectrum", "U E A length hA m hm", "Proposition 2: rooted aggregation"),
    ("Sampling", "unrooted_sample_spectrum", "U E A length h hA hbound m hm0 hm", "Proposition 2: unrooted aggregation"),
    ("Inversion", "recover_transform", "n w", "Theorem 3: decoder"),
    ("Inversion", "transform_injective", "n u v hg", "Theorem 3: injectivity"),
    ("Inversion", "rooted_curve_equivalence", "N u v", "Theorem 4: rooted equivalence"),
    ("Inversion", "recover_rooted_curve", "N w", "Theorem 4: rooted decoder"),
    ("Inversion", "unrooted_deficit_step", "N h j w hhalf hj", "Theorem 5: triangular step"),
    ("Inversion", "unrooted_tail_equivalence", "N h u v hN hhalf", "Theorem 5: tail equivalence"),
    ("Inversion", "unrooted_curve_equivalence", "N h u v hN hhalf", "Theorem 5: full equivalence"),
    ("LowerBound", "positive_linear_collision", "h M hM F", "Theorem 6: positive dimension obstruction"),
    ("LowerBound", "insufficient_depths", "N h M hM depth", "Theorem 6: insufficient observations"),
    ("Sampling", "marked_path_curve", "N h w hN m hm0 hm", "Theorem 6: actual marked-path means"),
    ("LowerBound", "marked_path_collision", "N h M hhalf hM depth hdepth", "Theorem 6: path collision"),
    ("ShapeSampling", "cutList_sizes", "t offset", "Theorem 7: actual cut cardinalities"),
    ("ShapeSampling", "rootedMean_is_sampleMean", "t m hm", "Theorem 7: actual rooted means"),
    ("ShapeSampling", "unrootedMean_is_sampleMean", "t m hm0 hm", "Theorem 7: actual unrooted means"),
    ("Shapes", "growing_ambiguity", "k", "Theorem 7: uniform topology ambiguity"),
    ("Shapes", "growing_actual_ambiguity", "k m hm0 hm", "Theorem 7: actual sampling ambiguity"),
]


def header(text, name):
    match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", text)
    if not match:
        raise ValueError(f"Missing theorem {name}")
    end = text.index(" := by", match.start())
    return text[match.start():end]


def artifacts():
    definitions = (ROOT / NS / "Defs.lean").read_text()
    preamble = "\n\nnamespace RarefactionSpectrumChallenge\nopen Finset RarefactionSpectrum RarefactionSpectrum.Shape\n\n"
    challenge = definitions + preamble
    solution = "import RarefactionSpectrum.Main\n" + preamble
    for module, name, args, _ in TARGETS:
        signature = header((ROOT / NS / f"{module}.lean").read_text(), name)
        original = f"{NS}.{'Shape.' if module in ('Shapes', 'ShapeSampling') else ''}{name}"
        challenge += signature + " := by\n  sorry\n\n"
        solution += signature + f" := by\n  exact {original} {args}\n\n"
    return {
        "Challenge.lean": challenge + "end RarefactionSpectrumChallenge\n",
        "Solution.lean": solution + "end RarefactionSpectrumChallenge\n",
        "comparator.json": json.dumps({
            "challenge_module": f"{NS}.Challenge",
            "solution_module": f"{NS}.Solution",
            "theorem_names": [f"RarefactionSpectrumChallenge.{name}" for _, name, _, _ in TARGETS],
            "definition_names": [],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            "enable_nanoda": True,
        }, indent=2) + "\n",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    directory = ROOT / "palomar" / NS
    for name, text in artifacts().items():
        path = directory / name
        if args.check:
            assert path.read_text() == text, f"Out-of-date {path}"
        else:
            path.write_text(text)
    assert len({name for _, name, _, _ in TARGETS}) == len(TARGETS)
    # Strip nested block comments and line comments before admission checking.
    for path in list((ROOT / NS).glob("*.lean")) + [directory / "Solution.lean"]:
        text = path.read_text()
        text = re.sub(r"/-.*?-/", "", text, flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text), path
    challenge = (directory / "Challenge.lean").read_text()
    assert challenge.count("  sorry\n") == len(TARGETS)
    assert challenge.startswith("import Mathlib\n")
    assert re.findall(r"(?m)^import (.+)$", challenge) == ["Mathlib"]
    print(f"{len(TARGETS)} unique literal target signatures and copied definitions agree.")
    print("No admissions/custom axioms in proof library or Solution. Challenge holes are intentional.")
    print("Source checks only: Lean elaboration, axiom execution and Comparator were not run.")


if __name__ == "__main__":
    main()
