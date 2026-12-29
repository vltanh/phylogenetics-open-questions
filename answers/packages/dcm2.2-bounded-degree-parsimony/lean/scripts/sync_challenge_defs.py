#!/usr/bin/env python3
"""Mirror statement definitions by source module, preserving matcher boundaries."""

import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "palomar/OPR/ChallengeDefs"


def block(module, declaration):
    source = (ROOT / "OPR" / f"{module}.lean").read_text()
    start = source.index("\n" + declaration) + 1
    stop = source.find("\n\n", start)
    return source[start:] if stop == -1 else source[start:stop]


def blocks(module, names):
    return [block(module, name) for name in names]


def definitions():
    return {
        "Defs": None,
        "Semantic": [
            *blocks("Semantic", ["def change", "inductive Extension"]),
            "namespace Extension",
            *blocks("Semantic", ["def root", "def cost"]),
            "end Extension",
        ],
        "Structural": [
            "namespace BTree",
            *blocks("Structural", ["def bind", "inductive Same"]),
            "end BTree",
            *blocks("Structural", [
                "inductive Port", "def graft", "def ValidShape", "inductive Skeleton",
            ]),
            "namespace Skeleton",
            block("Structural", "inductive Refines"),
            "end Skeleton",
            *blocks("Structural", ["def skeletonCherry", "def skeletonComb", "def skeleton ("]),
        ],
        "Bounds": [
            "namespace Skeleton",
            *blocks("Bounds", ["def leaves", "def degrees"]),
            "end Skeleton",
            *blocks("Bounds", ["def unrootedDegrees", "def clauseSize", "def outputMatrix"]),
        ],
        "Reduction": blocks("Reduction", [
            "def booleanModes", "def complete", "def clauseTrue",
            "def profileScore", "def profileBase", "def unsatisfied",
        ]),
        "Budget": blocks("Budget", ["def booleanUnsatisfied"]),
        "Main": [
            *blocks("Main", ["def treeScore", "inductive ProfileExtension"]),
            "namespace ProfileExtension",
            block("Main", "def cost"),
            "end ProfileExtension",
            block("Main", "def OPRFeasible"),
        ],
        "Sparsity": blocks("Sparsity", ["def background", "def difference", "def characterDistance"]),
        "Radius": [
            *blocks("Radius", [
                "abbrev BinaryCharacter", "def active (", "def activeVars", "def siteDistance",
                "def siteScore", "def binaryProfileScore", "structure CharacterRow",
                "def modeTable", "def compileCharacter", "def rowValue", "def compileProfile",
                "def rowScore", "def constantCost", "def bucketCost", "def bestMode",
                "def optimizeRows", "def optimizeProfile", "inductive BinaryProfileExtension",
            ]),
            "namespace BinaryProfileExtension",
            block("Radius", "def cost"),
            "end BinaryProfileExtension",
            block("Radius", "def BinaryOPRFeasible"),
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not args.check:
        TARGET.mkdir(exist_ok=True)
    for module, declarations in definitions().items():
        source = (ROOT / "OPR" / f"{module}.lean").read_text()
        if declarations is None:
            content = source
        else:
            imports = re.findall(r"^import OPR\.(\w+)$", source, re.M)
            header = "\n".join(f"import OPR.ChallengeDefs.{name}" for name in imports)
            content = "\n\n".join([header, "namespace OPR", *declarations, "end OPR"]) + "\n"
        target = TARGET / f"{module}.lean"
        if args.check:
            if not target.is_file() or target.read_text() != content:
                raise SystemExit(f"{target.name} differs from the library definitions")
        else:
            target.write_text(content)
    if args.check:
        print("Independent Challenge modules match the library definitions")


if __name__ == "__main__":
    main()
