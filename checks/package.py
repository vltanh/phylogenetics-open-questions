"""Produce deterministic standalone Lean projects, package archives and SHA-256 manifests."""

from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from subprocess import run
import sys
import tomllib
from zipfile import ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
NAME = tomllib.loads((LEAN / "lakefile.toml").read_text())["name"]
SUFFIXES = {".lean", ".json", ".toml", ".yaml", ".py", ".md", ".tex", ".pdf", ".txt"}


def members(directory):
    for f in sorted(directory.iterdir()):
        if f.name.startswith(".") or f.name == "__pycache__":
            continue
        if f.is_dir():
            yield from members(f)
        elif f.suffix in SUFFIXES or f.name in {"lean-toolchain", "LICENSE"}:
            yield f


def local_files():
    for folder in ("checks", "docs", "lean"):
        yield from members(ROOT / folder)
    yield ROOT / "LICENSE"
    yield ROOT / "README.md"
    if (ROOT / "CLAIM_MAP.md").exists():
        yield ROOT / "CLAIM_MAP.md"


def lean_files():
    files = {f.relative_to(LEAN).as_posix(): f.read_bytes() for f in members(LEAN)}
    files["LICENSE"] = (ROOT / "LICENSE").read_bytes()
    if NAME == "Bicomb" and not (LEAN / "GroupElimination").exists():
        model = "../../aldous1996.2-group-elimination/lean"
        line = f'srcDir = "{model}"\n'.encode()
        if files["lakefile.toml"].count(line) != 1:
            raise ValueError("Unexpected location of the splitting kernel library")
        files["lakefile.toml"] = files["lakefile.toml"].replace(line, b"")
        for f in members(LEAN / model / "GroupElimination"):
            files[f"GroupElimination/{f.name}"] = f.read_bytes()
    return files


def archive(files):
    data = BytesIO()
    with ZipFile(data, "w") as bundle:
        for path, content in sorted(files.items()):
            info = ZipInfo(path)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            bundle.writestr(info, content)
    return data.getvalue()


def manifest(files):
    return "".join(f"{sha256(data).hexdigest()}  {path}\n"
                   for path, data in sorted(files.items())).encode()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="require byte-identical artifacts")
    parser.add_argument("--lean-only", action="store_true", help="select the standalone Lean archive")
    args = parser.parse_args()
    sync = (["checks/sync_palomar.py"] if NAME == "Bicomb" else
            ["lean/scripts/sync_challenge_defs.py", "--check"])
    run([sys.executable, "-B", *sync], cwd=ROOT, check=True)
    project = lean_files()
    output = {"submission.zip": archive(project)}
    if not args.lean_only:
        files = {f.relative_to(ROOT).as_posix(): f.read_bytes() for f in local_files()}
        if NAME == "Bicomb":
            materialized = {k: v for k, v in files.items() if not k.startswith("lean/")}
            materialized.update({"lean/" + k: v for k, v in project.items() if k != "LICENSE"})
            output["palomar-source.zip"] = archive(materialized)
    for path, data in list(output.items()):
        output[path + ".sha256"] = manifest({path: data})
    if not args.lean_only:
        output["MANIFEST.sha256"] = manifest({**files, **output})
    for path, data in output.items():
        f = ROOT / path
        if args.check:
            if not f.is_file() or f.read_bytes() != data:
                raise SystemExit(f"Archive or checksum differs: {path}")
        else:
            f.write_bytes(data)
    print(manifest({"submission.zip": output["submission.zip"]}).decode(), end="")


if __name__ == "__main__":
    main()
