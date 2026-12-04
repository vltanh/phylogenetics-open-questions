import argparse
from pathlib import Path
import re


ALPHABET = "arndcqeghilkmfpstwyv"
NUMBER = r"[\deE+.-]+"


def prepare(initial_grammar):
    rows = {}
    for line in Path("input.fasta").read_text().splitlines():
        if line.startswith(">"):
            name = line[1:]
            rows[name] = ""
        else:
            rows[name] += line.lower()
    tree = Path("tree.nwk").read_text().strip()
    stockholm = [
        "# STOCKHOLM 1.0",
        f"#=GF NH {tree}",
        *(f"{name} {sequence}" for name, sequence in rows.items()),
        "//",
    ]
    Path("input.stk").write_text("\n".join(stockholm) + "\n")
    source = initial_grammar.read_text()
    if "(update-rules 1)" not in source:
        raise ValueError("Expected the released training grammar's update rule")
    Path("nullprot.eg").write_text(source.replace("(update-rules 1)", "(update-rules 0)"))


def export(trained_grammar):
    chain = trained_grammar.read_text().split("(update-policy rev)", 1)[1]
    frequencies = {
        aa: float(value)
        for aa, value in re.findall(rf"\(initial \(state \(([a-z])\)\) \(prob ({NUMBER})\)\)", chain)
    }
    rates = {
        (a, b): float(value)
        for a, b, value in re.findall(
            rf"\(mutate \(from \(([a-z])\)\) \(to \(([a-z])\)\) \(rate ({NUMBER})\)\)", chain
        )
    }
    total = sum(frequencies.values())
    frequencies = {aa: frequencies[aa] / total for aa in ALPHABET}
    scale = sum(frequencies[a] * value for (a, _), value in rates.items())
    table = []
    for i, a in enumerate(ALPHABET[1:], 1):
        row = []
        for b in ALPHABET[:i]:
            forward = rates.get((a, b), 0.0)
            reverse = rates.get((b, a), 0.0)
            if abs(frequencies[a] * forward - frequencies[b] * reverse) > 1e-6:
                raise ValueError(f"Detailed balance fails for {a} and {b}")
            row.append(0.5 * (forward / frequencies[b] + reverse / frequencies[a]))
        table.append(" ".join(f"{value:.12g}" for value in row))
    frequencies_line = " ".join(f"{frequencies[a]:.12g}" for a in ALPHABET)
    Path("xr-reversible.paml").write_text("\n".join([*table, "", frequencies_line]) + "\n")
    tree = Path("tree.nwk").read_text()
    scaled = re.sub(rf":({NUMBER})", lambda m: f":{float(m[1]) * scale:.12f}", tree)
    Path("xr-scaled.nwk").write_text(scaled)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("grammar", type=Path)
    parser.add_argument("--export", action="store_true")
    args = parser.parse_args()
    if args.export:
        export(args.grammar)
    else:
        prepare(args.grammar)
