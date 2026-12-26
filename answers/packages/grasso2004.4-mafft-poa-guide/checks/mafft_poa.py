"""Run MAFFT's guide-only mode followed by stock Progressive POA."""

import argparse
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

AMINO_ACIDS = frozenset("ACDEFGHIKLMNPQRSTVWY")
LENGTH = re.compile(r":\s*[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[Ee][+-]?\d+)?")
TOKEN = re.compile(r"[(),;]|:\s*[^\s(),;:]+|:|[^\s(),;:]+")
LEAF = re.compile(r"([1-9][0-9]*)(?:_q\1)?")


def load_fasta(path):
    records = {}
    name = None
    for line in path.read_text().splitlines():
        if line.startswith(">"):
            name = line[1:].strip()
            if not name or name in records:
                raise ValueError("FASTA requires distinct nonempty headers")
            records[name] = []
        elif line.strip():
            if name is None:
                raise ValueError("FASTA must begin with a header")
            records[name].append("".join(line.split()).upper())
    output = [(name, "".join(fragments)) for name, fragments in records.items()]
    if not output or any(not seq or set(seq) - AMINO_ACIDS for _, seq in output):
        raise ValueError("Expected nonempty protein sequences using the 20 standard amino acids")
    return output


def guide_edges(newick, n):
    """Parse binary MAFFT Newick and emit child representatives in postorder."""
    frames = [[]]
    edges = []
    seen = set()
    need_clade = True
    may_have_length = False
    for item in TOKEN.findall(newick):
        if need_clade is None:
            raise ValueError("Unexpected token after the guide tree terminator")
        if item.startswith(":"):
            if not may_have_length or not LENGTH.fullmatch(item):
                raise ValueError(f"Unexpected branch length in the guide: {item!r}")
            may_have_length = False
            continue
        if not need_clade and len(frames) == 1 and item != ";":
            raise ValueError("Unexpected token after the guide tree root")
        may_have_length = False
        if item == "(" and need_clade:
            frames.append([])
        elif item == "," and not need_clade and len(frames[-1]) == 1:
            need_clade = True
        elif item == ")" and not need_clade and len(frames) > 1 and len(frames[-1]) == 2:
            a, b = frames.pop()
            edges.append((a, b))
            frames[-1].append(min(a, b))
            may_have_length = True
        elif item == ";" and not need_clade and len(frames) == 1 and len(frames[0]) == 1:
            need_clade = None
        elif need_clade and (leaf := LEAF.fullmatch(item)):
            index = int(leaf[1])
            if index > n or index in seen:
                raise ValueError(f"Repeated or out-of-range guide index {index}")
            seen.add(index)
            frames[-1].append(index)
            need_clade = False
            may_have_length = True
        else:
            raise ValueError(f"Unexpected token in the binary MAFFT guide: {item!r}")
    if need_clade is not None or len(seen) != n:
        raise ValueError("Guide ended early or did not contain each input sequence")
    return edges


def write_scores(path, edges):
    path.write_text("".join(f"q{a}\tq{b}\t{len(edges) - step}\n"
                            for step, (a, b) in enumerate(edges)))


def read_clustal(path, sequences):
    lines = path.read_text().splitlines()
    if not lines or not lines[0].startswith("CLUSTAL"):
        raise ValueError("POA did not return a CLUSTAL alignment")
    fragments = {f"q{i}": [] for i in range(1, len(sequences) + 1)}
    for line in lines[1:]:
        if line.strip() and not line[0].isspace():
            name, letters = line.split()[:2]
            fragments[name].append(letters.upper())
    output = ["".join(fragments[f"q{i}"]) for i in range(1, len(sequences) + 1)]
    if len(set(map(len, output))) != 1 or any(
        alignment.replace("-", "") != original for alignment, original in zip(output, sequences)
    ):
        raise ValueError("POA dropped or altered a source sequence")
    return output


def guide_and_align(records, mafft, poa, matrix, workspace, mode):
    n = len(records)
    if n == 1:
        return [records[0][1]]
    if n > 46340:
        raise ValueError("The pinned POA release stores n squared in a signed int")
    guide_input = workspace / "input.fa"
    guide_input.write_text("".join(f">q{i}\n{seq}\n"
                                   for i, (_, seq) in enumerate(records, 1)))
    args = [str(mafft), "--amino", "--thread", "1", "--retree", "0", "--treeout"]
    if mode == "parttree":
        args.append("--parttree")
    steps = subprocess.run(args + [str(guide_input)], cwd=workspace, text=True,
                           stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=False)
    if steps.returncode:
        raise RuntimeError(steps.stderr)
    newick = guide_input.with_suffix(".fa.tree").read_text().rstrip()
    if mode == "parttree" and not newick.endswith(";"):
        newick += ";"
    edges = guide_edges(newick, n)
    scores = workspace / "scores.tsv"
    write_scores(scores, edges)
    output = workspace / "output.aln"
    steps = subprocess.run(
        [str(poa), "-read_fasta", str(guide_input), "-do_global", "-do_progressive",
         "-read_pairscores", str(scores), "-preserve_seqorder", "-clustal", str(output), str(matrix)],
        cwd=workspace, text=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=False,
    )
    if steps.returncode or not output.is_file():
        raise RuntimeError(steps.stderr)
    actual = [(int(source), int(target)) for source, target in re.findall(
        r"^Fusing cluster (\d+) .* --> (\d+) ", steps.stderr, re.MULTILINE
    )]
    if actual != [(max(a, b) - 1, min(a, b) - 1) for a, b in edges]:
        raise ValueError("POA did not execute the requested guide merges")
    return read_clustal(output, [seq for _, seq in records])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="protein FASTA")
    parser.add_argument("output", type=Path, help="aligned FASTA")
    parser.add_argument("--mafft", type=Path, required=True)
    parser.add_argument("--poa", type=Path, required=True)
    parser.add_argument("--matrix", type=Path, required=True)
    parser.add_argument("--mode", choices=("6mer", "parttree"), default="6mer")
    parser.add_argument("--scratch", type=Path, default=(
        Path.home() / ".local/state/agent-scratch/grasso2004.4"
    ))
    args = parser.parse_args()
    records = load_fasta(args.input)
    args.scratch.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.scratch) as workspace:
        aligned = guide_and_align(records, args.mafft.resolve(), args.poa.resolve(),
                                  args.matrix.resolve(), Path(workspace).resolve(), args.mode)
    with args.output.open("x") as out:
        for (name, _), row in zip(records, aligned):
            out.write(f">{name}\n{row}\n")


if __name__ == "__main__":
    main()
