"""Run local STELAR-X inference on explicitly rooted genes with any root degree."""

from argparse import ArgumentParser
from itertools import count
from pathlib import Path
from shutil import which
import re
import subprocess
from tempfile import TemporaryDirectory


def choose_sentinel(newicks):
    prefix = "STELAR_X_ARTIFICIAL_OUTGROUP_"
    pattern = re.compile(prefix + r"([0-9]+)")
    suffixes = {match.group(1) for tree in newicks for match in pattern.finditer(tree)}
    for i in count():
        if str(i) not in suffixes:
            return f"{prefix}{i}"


def graft(newick, sentinel):
    tree = newick.strip()
    if not tree.endswith(";"):
        raise ValueError("expected a complete Newick tree ending in a semicolon")
    return f"({tree[:-1]},{sentinel});"


def drop_sentinel(newick, sentinel):
    tree = newick.strip()
    if tree.startswith(f"({sentinel},") and tree.endswith(");"):
        return tree[len(sentinel) + 2:-2] + ";"
    if tree.startswith("(") and tree.endswith(f",{sentinel});"):
        return tree[1:-len(sentinel) - 3] + ";"
    raise ValueError("expected the artificial taxon to be a direct child of the inferred root")


def run_checked(command, directory):
    outcome = subprocess.run(command, cwd=directory, capture_output=True, text=True, check=False)
    if outcome.returncode:
        raise RuntimeError(outcome.stderr or outcome.stdout)
    return outcome.stdout + outcome.stderr


def newick_label(name):
    return "'" + name.replace("'", "''") + "'"


def infer_local(executable, genes, directory, threads):
    """Run S1 with an administrative star and remove the artificial outgroup."""
    genes = tuple(genes)
    if not genes:
        raise ValueError("expected at least one explicitly rooted gene tree")
    sentinel = choose_sentinel(genes)
    directory = directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=directory) as scratch_name:
        scratch = Path(scratch_name)
        source = scratch / "lifted-genes.tre"
        target = scratch / "lifted-species.tre"
        taxa = scratch / "taxa.txt"
        source.write_text("\n".join(graft(tree, sentinel) for tree in genes) + "\n")
        run_checked([executable, "-i", str(source), "--extract-taxa", "--taxa-set",
                     "union", "-o", str(taxa), "--cpu"], scratch)
        originals = [name for name in taxa.read_text().splitlines() if name != sentinel]
        if len(originals) < 3:
            raise ValueError("the rooted triplet problem requires at least three distinct taxa")
        star = "(" + ",".join(map(newick_label, originals)) + ");"
        with source.open("a") as stream:
            stream.write(graft(star, sentinel) + "\n")
        log = run_checked([
            executable, "-i", str(source), "-o", str(target), "--cpu", "--threads", str(threads),
            "--search-space", "S1", "--keep-polytomy-during-inference",
        ], scratch)
        return drop_sentinel(target.read_text(), sentinel), log


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("-i", "--input", type=Path, required=True)
    parser.add_argument("-o", "--output", type=Path, required=True)
    parser.add_argument("--stelarx", default="stelarx")
    parser.add_argument("--threads", default=2, type=int)
    args = parser.parse_args()
    executable = which(args.stelarx)
    if not executable:
        parser.error("the STELAR-X v2.0.0 executable was not found")
    genes = [line.strip() for line in args.input.read_text().splitlines() if line.strip()]
    scratch = Path.home() / ".local/state/agent-scratch/stelar-root-adapter"
    result, _ = infer_local(str(Path(executable).resolve()), genes, scratch, args.threads)
    args.output.write_text(result + "\n")


if __name__ == "__main__":
    main()
