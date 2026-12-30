"""Rebuild pinned CPU sources and compare native inference with exact small cases."""

import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from verify import check_native
from verify_local import examples

ROOT = Path(__file__).resolve().parents[1]


def digest(folder, extensions):
    files = sorted(p for p in (folder / "src").rglob("*") if p.suffix in extensions)
    checksum = hashlib.sha256()
    for file in files:
        checksum.update(
            file.relative_to(folder).as_posix().encode() + b"\0" + file.read_bytes()
        )
    return files, checksum.hexdigest()


def precision_test(classes, folder):
    """Exercise exact accumulation beyond a machine word and fail closed on bad input."""
    source, scores = folder / "small.nwk", folder / "large.tsv"
    source.write_text("((t0,t1),(t2,t3));\n")
    splits = [(1, 2), (4, 8), (3, 12), (1, 12), (2, 12), (3, 4), (3, 8)]

    def invoke(unit, transitions):
        scores.write_text("".join(f"{a:x}\t{b:x}\t{unit}\n" for a, b in transitions))
        return subprocess.run(
            [
                "java",
                "-XX:-UsePerfData",
                f"-Djava.io.tmpdir={folder}",
                "-cp",
                str(classes),
                "MulticopyBridge",
                str(source),
                str(scores),
            ],
            check=False,
            text=True,
            capture_output=True,
        )

    large = 1 << 70
    outcome = invoke(large, splits)
    assert outcome.returncode == 0, outcome.stderr
    assert f"TAGGED_RESULT\t{3 * large}\t" in outcome.stdout
    overflow = invoke(1 << 126, splits)
    assert overflow.returncode and "Int128 bound failed" in overflow.stderr
    missing = invoke(1, splits[1:])
    assert missing.returncode and "Unexpected or duplicate transition" in missing.stderr


def verify(astral, aster, scratch):
    pins = json.loads((ROOT / "checks/upstream.json").read_text())
    java, first = digest(astral, {".java"})
    assert first == pins["astral_x"]["source_sha256"]
    with TemporaryDirectory(dir=scratch, prefix="native.") as temp:
        folder = Path(temp)
        classes = folder / "classes"
        classes.mkdir()
        javac = [
            "javac",
            "-J-XX:-UsePerfData",
            f"-J-Djava.io.tmpdir={folder}",
            "--release",
            "17",
            "-encoding",
            "UTF-8",
            "-d",
            str(classes),
        ]
        subprocess.run([*javac, *map(str, java)], check=True)
        subprocess.run(
            [
                *javac,
                "-cp",
                str(classes),
                "-Xlint:all",
                "-Werror",
                str(ROOT / "code/MulticopyBridge.java"),
            ],
            check=True,
        )
        examples(classes, folder)
        precision_test(classes, folder)
        print("PASS ASTRAL-X local transitions, exact score scale and traceback")
        if aster is not None:
            _, second = digest(aster, {".cpp", ".hpp", ".c"})
            assert second == pins["aster"]["source_sha256"]
            binary = folder / "astral-pro"
            subprocess.run(
                [
                    "g++",
                    "-std=c++17",
                    "-O2",
                    "-pthread",
                    str(aster / "src/astral-pro.cpp"),
                    "-o",
                    str(binary),
                ],
                check=True,
                env=dict(os.environ, TMPDIR=str(folder)),
            )
            assert check_native(binary, folder, classes)
            print("PASS ASTER tagging followed by ASTRAL-X local inference")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--astral-x", required=True, type=Path)
    parser.add_argument("--aster", type=Path)
    parser.add_argument("--scratch", required=True, type=Path)
    args = parser.parse_args()
    verify(args.astral_x, args.aster, args.scratch)
