"""Write or check the rational tables for the equal-depth Blackwell witness."""

from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction

from independent import leaf_likelihoods, martingale_coupling, posterior_atoms
from verify import P, Q, U, V


def vector(values):
    return "![" + ", ".join(str(value) for value in values) + "]"


def source():
    p, q, u, v = (posterior_atoms(leaf_likelihoods(d, Fraction(1, 2))) for d in (P, Q, U, V))
    columns = martingale_coupling(u, v)
    lines = [
        "module", "", "public import Mathlib", "", "@[expose] public section", "",
        "namespace TreeDomination", "",
    ]
    for name, atoms in (("p", p), ("q", q), ("u", u), ("v", v)):
        means = sorted(atoms)
        lines.extend([
            f"def {name}Means : Fin {len(means)} → ℚ := " + vector(means), "",
            f"def {name}Rows (s : Bool) : Fin {len(means)} → ℚ :=",
            "  if s then",
            "    " + vector(atoms[x] * (1 + x) for x in means),
            "  else",
            "    " + vector(atoms[x] * (1 - x) for x in means),
            "",
        ])
    lines.extend([
        f"def uvKernel : Fin {len(u)} → Fin {len(v)} → ℚ :=",
        "  ![",
        ",\n".join("    " + vector(columns[y].get(x, Fraction()) / u[x] for y in sorted(v)) for x in sorted(u)),
        "  ]", "", "end TreeDomination", "",
    ])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = Path(__file__).resolve().parents[1] / "lean/TreeDomination/RationalTables.lean"
    generated = source()
    if args.write:
        path.write_text(generated)
    elif path.read_text() != generated:
        raise SystemExit("rational tables differ from the exact likelihood and coupling calculation")
