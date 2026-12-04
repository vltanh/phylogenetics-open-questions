"""Compute exact rational ASTRAL-Pro GDL margin certificates."""
import argparse
import json
from pathlib import Path

from margin import read_tree, report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tree", type=Path)
    args = cli.parse_args()
    tree = read_tree(json.loads(args.tree.read_text()))
    checks = list(report(tree))
    margins = [{"quartet": q, "terminal_uniform_coefficient": str(b), "margin_lower_bound": str(m)}
               for q, b, m in checks]
    print(json.dumps({"sufficient_condition_holds": all(m > 0 for _, _, m in checks),
                      "margins": margins}, indent=2))


if __name__ == "__main__":
    main()
