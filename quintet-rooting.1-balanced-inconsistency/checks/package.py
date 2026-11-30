#!/usr/bin/env python3
"""Synchronize the independent Palomar interfaces and build the review archive.

This is a source/byte-level check. It does not compile Lean, execute Comparator,
or establish kernel verification.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar/QRInconsistency"
TARGETS = [
    ("Profiles", "profile_identities", "x y z"),
    ("Profiles", "positive_profile", "x y z hx hy hz"),
    ("Profiles", "law_normalizes", "x y z"),
    ("Main", "profileGap_pos", "x y z hx hy hz"),
    ("Scores", "cross_ge_within", "a b c d"),
    ("Scores", "gap_plus", "common weight u v a b c d"),
    ("Scores", "gap_minus", "common weight u v a b c d"),
    ("Scores", "minimum_gap", "common weight u v a b c d"),
    ("Scores", "cone_iff_wrong", "common u v a b c d"),
    ("Scores", "full_score_wrong", "f hf"),
    ("Scores", "full_weighted_wrong", "f weight hf hw hc"),
    ("FiniteExperiment", "six_cones_cover", "f hne"),
    ("FiniteExperiment", "final_draw_gap", "p hp hpsum ha hb hq a b"),
    ("FiniteExperiment", "finite_cone_mass", "p hp hpsum hm hq n"),
    ("FiniteExperiment", "total_squared_error", "p hpsum n"),
    ("FiniteExperiment", "finite_order_concentration", "p hp hpsum hg hgap n hn"),
    ("Main", "balanced_failure_bound", "x y z weight hx hy hz hw n"),
    ("Main", "balanced_positive_error", "x y z weight hx hy hz hw n hn"),
    ("Main", "balanced_eventual_error", "x y z weight hx hy hz hw"),
    ("Main", "balanced_not_tendsto_zero", "x y z weight hx hy hz hw"),
    ("Main", "strict_witness_excludes_minimizer", "score truth witness chosen hw hm"),
    ("Profiles", "ratio_gt_six", "x y z hx hy hz"),
    ("Profiles", "ratio_family", "t ht"),
]


def definitions(module):
    text = (LEAN / "QRInconsistency" / f"{module}.lean").read_text()
    return text[text.index("namespace QRInconsistency"):].rstrip() + "\n"


def declaration(module, name):
    text = (LEAN / "QRInconsistency" / f"{module}.lean").read_text()
    match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text, re.M)
    if not match:
        raise ValueError((module, name))
    return match.group(0)[:-len(" := by")]


def generated():
    shared = "".join(f"-- BEGIN SHARED {name}\n{definitions(name)}-- END SHARED {name}\n\n"
                     for name in ["Defs", "FiniteDefs"])
    challenge = "import Mathlib\n\n" + shared + "namespace QRInconsistencyChallenge\n\nopen QRInconsistency\nopen scoped BigOperators Topology\n\n"
    solution = "import QRInconsistency.Main\n\nnamespace QRInconsistencyChallenge\n\nopen QRInconsistency\nopen scoped BigOperators Topology\n\n"
    for module, name, args in TARGETS:
        statement = declaration(module, name)
        challenge += statement + " := by\n  sorry\n\n"
        solution += statement + f" := by\n  exact QRInconsistency.{name} {args}\n\n"
    challenge += "end QRInconsistencyChallenge\n"
    solution += "end QRInconsistencyChallenge\n"
    comparator = {
        "challenge_module": "QRInconsistency.Challenge",
        "solution_module": "QRInconsistency.Solution",
        "theorem_names": ["QRInconsistencyChallenge." + name for _, name, _ in TARGETS],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import QRInconsistency.Main\n\n" + "\n".join(
        "#print axioms QRInconsistency." + name for _, name, _ in TARGETS) + "\n"
    return {
        PALOMAR / "Challenge.lean": challenge,
        PALOMAR / "Solution.lean": solution,
        PALOMAR / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        LEAN / "scripts/Audit.lean": audit,
    }


def strip_comments(text):
    # Lean nested block comments are handled explicitly; line comments separately.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("Unclosed Lean comment")
    return "".join(out)


def verify_sources():
    for path, expected in generated().items():
        if path.read_text() != expected:
            raise AssertionError(f"Stale generated interface: {path.relative_to(ROOT)}")
    for p in LEAN.rglob("*.lean"):
        if ".lake" in p.parts:
            continue
        code = strip_comments(p.read_text())
        forbidden = re.findall(r"\b(sorry|admit|axiom|unsafe)\b", code)
        if p == PALOMAR / "Challenge.lean":
            assert forbidden == ["sorry"] * len(TARGETS)
        else:
            assert not forbidden, (p, forbidden)
    assert (PALOMAR / "Challenge.lean").read_text().splitlines()[0] == "import Mathlib"
    print(f"PASS: {len(TARGETS)} exact interfaces, both canonical definition blocks, source admission audit.")


def source_files():
    excluded = {"submission.zip", "submission.zip.sha256", "manifest.sha256"}
    temporary = {".aux", ".log", ".out", ".fls", ".fdb_latexmk"}
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in excluded and p.suffix not in temporary
                  and not any(part in {".lake", "__pycache__"} for part in p.parts))


def archive():
    files = source_files()
    manifest = "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
                       for p in files)
    (ROOT / "manifest.sha256").write_text(manifest)
    with zipfile.ZipFile(ROOT / "submission.zip", "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in files + [ROOT / "manifest.sha256"]:
            zi = zipfile.ZipInfo(ROOT.name + "/" + p.relative_to(ROOT).as_posix(), (2026, 11, 29, 0, 0, 0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = 0o100644 << 16
            z.writestr(zi, p.read_bytes())
    digest = hashlib.sha256((ROOT / "submission.zip").read_bytes()).hexdigest()
    (ROOT / "submission.zip.sha256").write_text(digest + "  submission.zip\n")
    print(f"WROTE: deterministic submission archive, {len(files)} source/artifact files, SHA256 {digest}.")


def check_archive():
    with zipfile.ZipFile(ROOT / "submission.zip") as z:
        for p in source_files() + [ROOT / "manifest.sha256"]:
            assert z.read(ROOT.name + "/" + p.relative_to(ROOT).as_posix()) == p.read_bytes()
        expected = {ROOT.name + "/" + p.relative_to(ROOT).as_posix()
                    for p in source_files() + [ROOT / "manifest.sha256"]}
        assert set(z.namelist()) == expected
    actual = hashlib.sha256((ROOT / "submission.zip").read_bytes()).hexdigest()
    assert (ROOT / "submission.zip.sha256").read_text().split()[0] == actual
    for line in (ROOT / "manifest.sha256").read_text().splitlines():
        digest, path = line.split("  ", 1)
        assert hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == digest
    print("PASS: archive byte agreement, exact member set, manifest and archive hashes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        verify_sources()
        check_archive()
    else:
        for path, text in generated().items():
            path.write_text(text)
        verify_sources()
        archive()
        check_archive()
