"""Write the rational quartet fixture as FASTA and six fixed-length Newick trees."""

from math import log1p
from pathlib import Path

from verify import COUNTS, PATTERNS, RATES


def main():
    alphabet = "ACGT"
    rows = [
        "".join(alphabet[site[leaf]] * count for site, count in zip(PATTERNS, COUNTS))
        for leaf in range(4)
    ]
    Path("input.fasta").write_text("".join(f">T{i}\n{row}\n" for i, row in enumerate(rows)))
    for sibling in (1, 2, 3):
        b, c = (i for i in range(1, 4) if i != sibling)
        for option, rates in enumerate(RATES):
            t = [-0.75 * log1p(-4*p/300) for p in rates]
            tree = (
                f"(T0:{t[0]:.14g},T{sibling}:{t[sibling]:.14g},"
                f"(T{b}:{t[b]:.14g},T{c}:{t[c]:.14g}):{t[4]:.14g});\n"
            )
            Path(f"tree-{sibling}-{option}.nwk").write_text(tree)


if __name__ == "__main__":
    main()
