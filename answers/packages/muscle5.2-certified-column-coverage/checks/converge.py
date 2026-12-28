#!/usr/bin/env python3
"""Exact, stratified column-coverage stopping for a fixed MUSCLE5 generator.

Standard-library only. `inspect` is descriptive; only newly sampled validation
batches in `run` can produce a statistical certificate. Sampling is with
replacement, and a repeated seed remains a repeated draw even when cached.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import secrets
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Iterator, TextIO

STRATA = ("none", "abc", "acb", "bca")
GAPS = frozenset("-.")
Column = tuple[int, ...]


def rational(text: str) -> Fraction:
    """CLI decimals and fractions are exact, never binary floating point."""
    try:
        value = Fraction(text)
    except (ValueError, ZeroDivisionError) as exc:
        raise argparse.ArgumentTypeError("expected a rational number") from exc
    if not 0 < value < 1:
        raise argparse.ArgumentTypeError("value must be strictly between zero and one")
    return value


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def fasta(lines: Iterable[str]) -> dict[str, str]:
    records: dict[str, str] = {}
    current: str | None = None
    chunks: list[str] = []

    def finish() -> None:
        if current is not None:
            if current in records:
                raise ValueError(f"duplicate sequence identifier: {current!r}")
            seq = "".join(chunks).upper()
            if not seq:
                raise ValueError(f"empty sequence: {current!r}")
            if any(not ("A" <= c <= "Z" or c in GAPS or c == "*") for c in seq):
                raise ValueError(f"invalid sequence character in {current!r}")
            records[current] = seq

    for raw in lines:
        line = raw.strip()
        if not line:
            continue
        if line.startswith(">"):
            finish()
            current = line[1:].strip()
            if not current:
                raise ValueError("empty sequence identifier")
            chunks = []
        else:
            if current is None:
                raise ValueError("sequence data before a FASTA header")
            chunks.append("".join(line.split()))
    finish()
    if not records:
        raise ValueError("no FASTA records")
    return records


def efa(stream: TextIO) -> Iterator[tuple[str, dict[str, str]]]:
    """Read source EFA: a '<label' line precedes each aligned FASTA block."""
    label: str | None = None
    lines: list[str] = []
    for raw in stream:
        if raw.startswith("<"):
            if label is not None:
                yield label, fasta(lines)
            label = raw[1:].strip()
            if not label:
                raise ValueError("empty EFA replicate label")
            lines = []
        elif label is None:
            if raw.strip():
                raise ValueError("EFA content must begin with a '<label' header")
        else:
            lines.append(raw)
    if label is not None:
        yield label, fasta(lines)
    else:
        raise ValueError("empty EFA file")


def ungapped(records: dict[str, str]) -> dict[str, str]:
    return {name: "".join(c for c in seq if c not in GAPS) for name, seq in records.items()}


def columns(records: dict[str, str], reference: dict[str, str]) -> frozenset[Column]:
    """A literal column is the residue rank on every canonical input row.

    Zero means gap. Repeated identical letters at different positions are
    different residues. Output row order is immaterial; IDs and sequences are not.
    """
    if set(records) != set(reference):
        raise ValueError("alignment sequence identifiers differ from the input")
    if ungapped(records) != reference:
        raise ValueError("alignment changes an input sequence")
    widths = {len(seq) for seq in records.values()}
    if len(widths) != 1:
        raise ValueError("alignment rows have different widths")
    names = tuple(reference)
    ranks = [0] * len(names)
    result: set[Column] = set()
    for j in range(next(iter(widths))):
        key = []
        for i, name in enumerate(names):
            if records[name][j] in GAPS:
                key.append(0)
            else:
                ranks[i] += 1
                key.append(ranks[i])
        column = tuple(key)
        if not any(column):
            raise ValueError("all-gap alignment column")
        if column in result:
            raise ValueError("a literal nonempty column was repeated")
        result.add(column)
    if ranks != [len(reference[name]) for name in names]:
        raise ValueError("incomplete row projections")
    return frozenset(result)


def epoch_budget(delta: Fraction, epoch: int) -> Fraction:
    if not 0 < delta < 1 or epoch < 1:
        raise ValueError("invalid confidence budget or epoch")
    return delta / (epoch * (epoch + 1))


def batch_size(epsilon: Fraction, alpha: Fraction) -> int:
    """Smallest n with (1-epsilon)^n <= alpha, by exact integer arithmetic."""
    if not 0 < epsilon < 1 or not 0 < alpha < 1:
        raise ValueError("epsilon and alpha must lie in (0,1)")
    r = 1 - epsilon
    lo, hi = 0, 1
    while r ** hi > alpha:
        lo, hi = hi, 2 * hi
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if r ** mid <= alpha:
            hi = mid
        else:
            lo = mid
    assert r ** hi <= alpha < r ** (hi - 1)
    return hi


@dataclass
class Controller:
    epsilon: Fraction
    delta: Fraction
    seen: set[Column]
    epoch: int = 1
    certified: bool = False

    def plan(self) -> dict:
        alpha = epoch_budget(self.delta, self.epoch)
        n = batch_size(self.epsilon, alpha)
        return {"epoch": self.epoch, "alpha": str(alpha), "per_stratum": n,
                "zero_discovery_bound": str((1 - self.epsilon) ** n)}

    def observe(self, batch: dict[str, list[frozenset[Column]]]) -> dict:
        if self.certified:
            raise ValueError("controller already certified")
        plan = self.plan()
        if set(batch) != set(STRATA):
            raise ValueError("validation must contain all four guide-tree strata")
        if any(len(batch[s]) != plan["per_stratum"] for s in STRATA):
            raise ValueError("incomplete validation batch")
        frozen = frozenset(self.seen)
        counts = {s: sum(not c <= frozen for c in batch[s]) for s in STRATA}
        accepted = not any(counts.values())
        for samples in batch.values():
            for c in samples:
                self.seen.update(c)
        if not accepted and len(self.seen) <= len(frozen):
            raise AssertionError("a failed validation must add a literal column")
        record = {**plan, "seen_before": len(frozen), "seen_after": len(self.seen),
                  "replicates_with_unseen_columns": counts, "accepted": accepted}
        self.certified = accepted
        self.epoch += 1
        return record


def descriptive(sets: list[frozenset[Column]]) -> dict:
    counts: Counter[Column] = Counter()
    for c in sets:
        counts.update(c)
    return {"replicates": len(sets), "distinct_columns": len(counts),
            "n1_exactly_once": sum(v == 1 for v in counts.values()),
            "n2_exactly_twice": sum(v == 2 for v in counts.values()),
            "median_columns": statistics.median(map(len, sets)) if sets else None}


def inspect(path: Path, input_path: Path | None) -> dict:
    reference = fasta(input_path.read_text().splitlines()) if input_path else None
    if reference is not None and ungapped(reference) != reference:
        raise ValueError("input FASTA must be ungapped")
    sets = []
    with path.open() as stream:
        for _label, records in efa(stream):
            if reference is None:
                reference = ungapped(records)
            sets.append(columns(records, reference))
    return {"status": "descriptive-only", **descriptive(sets),
            "certificate": None,
            "reason": "An existing EFA does not establish fresh independent validation sampling."}


def write_fasta(stream: TextIO, records: dict[str, str]) -> None:
    for name, seq in records.items():
        stream.write(f">{name}\n{seq}\n")


def run(args: argparse.Namespace) -> dict:
    reference = fasta(args.input.read_text().splitlines())
    if ungapped(reference) != reference:
        raise ValueError("input FASTA must be ungapped")
    if not 1 <= args.seed_max <= 2**31 - 1:
        raise ValueError("seed-max must be in 1..2147483647")
    if args.max_draws < 0 or args.max_epochs < 1:
        raise ValueError("invalid run limit")
    binary = args.muscle.resolve(strict=True)
    if not binary.is_file() or not os.access(binary, os.X_OK):
        raise ValueError("muscle must name an executable file")
    args.outdir.mkdir(parents=True, exist_ok=False)
    canonical_input = args.outdir / "input.fa"
    with canonical_input.open("w") as stream:
        write_fasta(stream, reference)
    input_hash = digest(canonical_input)
    binary_hash = digest(binary)
    fixed_args = ["-threads", "1", "-consiters", str(args.consiters),
                  "-refineiters", str(args.refineiters)]
    if args.alphabet:
        fixed_args.append("-" + args.alphabet)
    report = {"status": "running", "epsilon": str(args.epsilon), "delta": str(args.delta),
              "guarantee": "Over the entire adaptive run, the probability of certifying a catalogue whose fresh four-guide cycle has unseen-column probability greater than epsilon is at most delta.",
              "target": "any unseen position-defined column in any of four fresh guide-stratum replicates",
              "per_stratum_consequence": "Every guide stratum individually has next-replicate unseen-column probability at most epsilon whenever the joint-cycle guarantee holds.",
              "sampling": "independent uniform integer seeds with replacement; zero excluded",
              "seed_domain": [1, args.seed_max], "strata": list(STRATA),
              "input_sha256": input_hash, "muscle_sha256": binary_hash,
              "muscle_executable": str(binary), "fixed_arguments": fixed_args,
              "draws": [], "epochs": [], "training_replicates": 0,
              "process_invocations": 0, "certificate": None,
              "conditions": ["The fixed executable with fixed input, flags and seed is a deterministic map.",
                             "The operating-system sampler supplies independent uniform seeds.",
                             "Coverage is for this finite seed domain and these four strata; it is not a correctness or posterior-probability claim."]}
    controller = Controller(args.epsilon, args.delta, set())
    cache: dict[tuple[str, int], tuple[dict[str, str], frozenset[Column]]] = {}
    observed: list[frozenset[Column]] = []
    output = args.outdir / "ensemble.efa"

    def save() -> None:
        (args.outdir / "report.json").write_text(json.dumps(report, indent=2) + "\n")

    def replicate(perm: str, seed: int, label: str, stream: TextIO):
        key = (perm, seed)
        cached = key in cache
        if not cached:
            with tempfile.TemporaryDirectory(prefix="muscle_coverage_", dir=args.outdir) as td:
                destination = Path(td) / "replicate.afa"
                command = [str(binary), "-align", str(canonical_input), "-output", str(destination),
                           "-perm", perm, "-perturb", str(seed), *fixed_args]
                proc = subprocess.run(command, capture_output=True, text=True, timeout=args.timeout)
                report["process_invocations"] += 1
                with (args.outdir / "muscle.log").open("a") as log:
                    log.write(json.dumps({"command": command, "returncode": proc.returncode}) + "\n")
                    log.write(proc.stdout + proc.stderr + "\n")
                if proc.returncode != 0:
                    raise RuntimeError(f"MUSCLE exited with code {proc.returncode}; see muscle.log")
                records = fasta(destination.read_text().splitlines())
                c = columns(records, reference)
                cache[key] = records, c
        records, c = cache[key]
        stream.write(f"<{label}\n")
        write_fasta(stream, records)
        stream.flush()
        observed.append(c)
        return c, cached

    try:
        with output.open("w") as stream:
            if args.training_efa:
                with args.training_efa.open() as training:
                    for label, records in efa(training):
                        c = columns(records, reference)
                        controller.seen.update(c)
                        observed.append(c)
                        report["training_replicates"] += 1
                        stream.write(f"<training.{report['training_replicates']}.{label}\n")
                        write_fasta(stream, records)
            # Seed zero is arbitrary training data, never a random validation draw.
            for perm in STRATA:
                c, _ = replicate(perm, 0, f"training.{perm}.0", stream)
                controller.seen.update(c)
                report["training_replicates"] += 1
            while controller.epoch <= args.max_epochs:
                plan = controller.plan()
                needed = len(STRATA) * plan["per_stratum"]
                if len(report["draws"]) + needed > args.max_draws:
                    report["status"] = "inconclusive-budget"
                    report["next_batch"] = plan
                    break
                batch = {s: [] for s in STRATA}
                # Cycle the four guide permutations; freeze the seen set for this entire epoch.
                for _ in range(plan["per_stratum"]):
                    for perm in STRATA:
                        seed = secrets.randbelow(args.seed_max) + 1
                        draw = len(report["draws"]) + 1
                        c, cached = replicate(perm, seed, f"{perm}.{seed}.draw{draw}", stream)
                        batch[perm].append(c)
                        report["draws"].append({"draw": draw, "epoch": controller.epoch,
                                                "stratum": perm, "seed": seed,
                                                "cached": cached, "columns": len(c)})
                decision = controller.observe(batch)
                report["epochs"].append(decision)
                if controller.certified:
                    report["status"] = "certified"
                    report["certificate"] = {"epsilon": str(args.epsilon), "delta": str(args.delta),
                                             "epoch": decision["epoch"],
                                             "seen_columns": len(controller.seen),
                                             "scope": "one fresh four-guide cycle under the recorded positive-seed distribution; hence each stratum individually"}
                    break
                save()
            else:
                report["status"] = "inconclusive-epoch-limit"
        if digest(canonical_input) != input_hash:
            raise RuntimeError("Canonical input changed during the run")
        if digest(binary) != binary_hash:
            raise RuntimeError("MUSCLE executable changed during the run")
        report["descriptive"] = descriptive(observed)
        report["ensemble_sha256"] = digest(output)
        save()
        return report
    except Exception as exc:
        report["status"] = "failed"
        report["certificate"] = None
        report["error"] = str(exc)
        save()
        raise


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    scan = sub.add_parser("inspect", help="descriptive EFA statistics; cannot certify old data")
    scan.add_argument("efa", type=Path)
    scan.add_argument("--input", type=Path)
    size = sub.add_parser("plan", help="exact validation batch sizes")
    size.add_argument("--epsilon", type=rational, default=Fraction(1, 10))
    size.add_argument("--delta", type=rational, default=Fraction(1, 20))
    size.add_argument("--epochs", type=int, default=3)
    live = sub.add_parser("run", help="generate, validate and save a new MUSCLE5 ensemble")
    live.add_argument("--input", type=Path, required=True)
    live.add_argument("--muscle", type=Path, required=True)
    live.add_argument("--outdir", type=Path, required=True)
    live.add_argument("--training-efa", type=Path)
    live.add_argument("--epsilon", type=rational, default=Fraction(1, 10))
    live.add_argument("--delta", type=rational, default=Fraction(1, 20))
    live.add_argument("--seed-max", type=int, default=2**31 - 1)
    live.add_argument("--max-draws", type=int, default=10000)
    live.add_argument("--max-epochs", type=int, default=1000)
    live.add_argument("--timeout", type=float, default=600)
    live.add_argument("--consiters", type=int, default=2)
    live.add_argument("--refineiters", type=int, default=100)
    live.add_argument("--alphabet", choices=("nt", "amino"))
    args = parser.parse_args()
    try:
        if args.command == "inspect":
            result = inspect(args.efa, args.input)
        elif args.command == "plan":
            if args.epochs < 1:
                raise ValueError("epochs must be positive")
            result = {"epsilon": str(args.epsilon), "delta": str(args.delta),
                      "epochs": [{"epoch": j, "alpha": str(epoch_budget(args.delta, j)),
                                  "per_stratum": batch_size(args.epsilon, epoch_budget(args.delta, j))}
                                 for j in range(1, args.epochs + 1)]}
        else:
            if args.consiters < 0 or args.refineiters < 0 or args.timeout <= 0:
                raise ValueError("invalid MUSCLE iteration count or timeout")
            result = run(args)
        print(json.dumps(result, indent=2))
        return 0
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired) as exc:
        print(json.dumps({"status": "error", "message": str(exc)}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
