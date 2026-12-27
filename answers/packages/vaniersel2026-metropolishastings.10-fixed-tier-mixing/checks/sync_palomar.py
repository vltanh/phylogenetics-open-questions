"""Synchronize independent statement signatures, proof wrappers and audit targets."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "lean"
LIB = "FixedTierMixing"
PAL = ROOT / "palomar" / LIB
NS = "FixedTierMixing"
TARGETS = {
    "metropolis_weight_symmetric": "adjacent degree hsym",
    "degree_ball_bound": "neighbors degree L hdegree x",
    "path_energy": "L f",
    "root_transport_congestion": "n hn",
    "master_variance_comparison": "N T D deg L n constant inverseGap variance route treeVariance treeEnergy masterEnergy hN hT hD hgap hvariance hroute htree henergy",
    "simple_tier_density": "trees simple master D hmaster hD hinject hfibers",
    "trace_gap_comparison": "p gap masterVar traceVar masterEnergy traceEnergy hp hgap hvariance hmaster henergy",
    "metropolis_law": "Q hq μ pos",
    "flow_floor": "Q μ pos lo δ low hd x y ne a b",
    "reversible_decay": "P μ p h hold f",
    "tv_decay": "P μ p total A h comp a b hold t x",
    "tv_mixing": "P μ p total A h ε comp a b e hold t x time",
    "localized_path": "N P μ p b hb low f S l x y w",
    "routed_card": "N d L g J r",
    "tree_comparison": "N P μ p b hb low J K U k shape B α ha lift f",
    "route_comparison": "N P μ p b H hb hh low high d L g J routes K A C ha tree lift",
    "master_comparison": "N P μ p b H hb hh low high d L g J routes K U k shape B α A ha hp lift tree",
    "mh_mixing": "N Q q μ δ h lo hi hd hh hl hu support hold law d L g J routes K U k shape B α A ha hp lift tree",
    "simulate_comparison": "N d s g P R μ p q b H A hp hh ha low high sim comp",
    "mh_bottleneck": "Q q μ pos total x t",
    "two_peaks": "Q q x y ne missing T",
    "hitting_exists": "P μ p B comp J j",
    "hitting_rows": "P μ p B comp J A ha",
    "expected_return": "P μ p total S prob pos mass s hs close x",
    "induced_comparison": "P μ p B comp J j A ha",
    "coordinate_path": "N H T J action A B x y change",
    "encoded_tree": "k w",
    "code_path": "N k J action x y edit",
    "code_unique": "k x y iso",
    "tree_embedding": "N k J action reflects",
    "tree_codes": "k A tree",
    "hazard_bound": "A L M nd count terminal",
    "marker_hazards": "A n r k size tree L count labels",
    "marker_cherry": "A L p t m d capacity pt tm td ne t0 m0 d0 stopM stopD",
    "preserve_fork": "C L p t q m c a w move live",
    "pendant_head": "M u v p c q b old clean different vb outside outV inV outB inB",
    "pendant_tail": "M u v p c q a b old clean uv ua ub va vb ab outside outU outV outA outB inU inA inB",
    "product_variance": "b hb f e edge",
    "embedded_variance": "N d g P μ p b hb low J emb f",
    "product_comparison": "N d L g P μ p b H hb hh low high J emb routes",
    "product_mixing": "N d L g Q q μ δ h lo hi hd hh hl hu support hold law J emb routes",
    "pendant_cover": "N n r S T hr enough step",
    "short_staging": "N n r L g small J route",
    "network_bound": "n r hn a μ p lo ratio hp hl hg sample law J display plan",
    "staged_layers": "N n r L S T plan",
    "layers_cost": "N P μ p b hb low f c S T R L layers",
    "display_variance": "N d g P μ p b hb low J M emb f",
    "layer_comparison": "N d R L g P μ p b H hb hh low high J M emb layers",
    "layer_mixing": "N d C L g Q q μ δ h lo hi hd hh hl hu support hold law J M emb layers",
    "proposal_law": "a d δ h hd sample",
    "coordinate_variance": "b hb f e edge",
    "charged_display": "N P μ p b hb low J k emb f",
    "marked_paths": "N J B D back way fib recover",
    "rotation_bound": "n r hn a μ p lo ratio hp hl hg sample law J display plan",
    "density_burn": "P μ p total R H h hr hh hc hold bound s hs x",
    "warm_mixing": "P μ p total R H h hr hh hc high hold bound s t hs x ε he ht",
    "ratio_obstruction": "Q q missing G hg",
    "sampler_mixing": "n r L d a μ δ h lo hi hd hh hl hu sample law J M display plan"
}
FILES = sorted((ROOT / LIB).glob("*.lean"))
CONFIG = {
    "challenge_module": LIB + ".Challenge",
    "solution_module": LIB + ".Solution",
    "theorem_names": [NS + "." + name for name in TARGETS],
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}


def signatures():
    found = {}
    for path in FILES:
        text = path.read_text()
        assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b", text), path
        if path.stem.endswith("Defs"):
            assert not re.search(r"^(?:theorem|lemma)\s", text, re.M), path
            for dep in re.findall(r"^(?:public )?import (\S+)", text, re.M):
                assert dep == "Mathlib" or (dep.startswith(LIB + ".") and dep.endswith("Defs")), path
        for match in re.finditer(r"^theorem (\w+)[\s\S]*? := by\n", text, re.M):
            name = match[1]
            assert name not in found and match[0].count("theorem ") == 1, name
            found[name] = match[0]
    assert set(found) == set(TARGETS)
    return found


def wrapper(headers, challenge):
    imports = ["ActionDefs", "CodeDefs", "ForkDefs", "TraceDefs", "WaitDefs", "NetworkDefs", "RotationDefs"] if challenge else ["Main"]
    deps = "\n".join("public import " + LIB + "." + dep for dep in imports)
    out = f"""module

{deps}

set_option autoImplicit false

@[expose] public section

namespace {NS}

open Finset
open scoped Classical

section
variable {{V : Type*}}

"""
    for name, args in TARGETS.items():
        if name == "path_energy":
            out += "end\n\n"
        proof = "sorry" if challenge else f"exact Proof.{name} {args}"
        out += headers[name] + "  " + proof + "\n\n"
    return out + "end " + NS + "\n"


def audit(headers):
    source = (ROOT / "scripts/Audit.template.txt").read_text()
    imports = ["import all " + LIB + "." + path.stem for path in FILES]
    imports.append("import all " + LIB)
    imports.append("import all " + CONFIG["solution_module"])
    source = source.replace("__IMPORTS__", "\n".join(imports))
    source = source.replace("__PAPER_RESULTS__", "  [" + ",\n   ".join(
        f'("{name}", ``{LIB}.Proof.{name})' for name in headers) + "]")
    return source.replace("__SOLUTION_RESULTS__", "  [" + ",\n   ".join(
        "``" + name for name in CONFIG["theorem_names"]) + "]")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    headers = signatures()
    for path, expected in {
        PAL / "Challenge.lean": wrapper(headers, True),
        PAL / "Solution.lean": wrapper(headers, False),
        PAL / "comparator.json": json.dumps(CONFIG, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit(headers),
    }.items():
        if args.check:
            assert path.read_text() == expected, path
        else:
            path.write_text(expected)


if __name__ == "__main__":
    main()
