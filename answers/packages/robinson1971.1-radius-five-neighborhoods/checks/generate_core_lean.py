#!/usr/bin/env python3
"""Produce the core data and Lean certificates from the explicit NNI graph.

Use --check to compare the generated modules with the package without writing.
The Lean kernel verifies tree insertion, the inverse index, every adjacency
row, distance labels, source shapes and histograms.
"""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path

from core_oracle import BASE, get_data, shape_histogram


def array(name, rows, is_list=True):
    typ = "(List ℕ)" if is_list else "ℕ"
    if is_list:
        lines = [str(list(row)) for row in rows]
    else:
        lines = [", ".join(map(str, rows[i:i + 100])) for i in range(0, len(rows), 100)]
    body = ",\n  ".join(lines)
    return f"noncomputable def {name} : Array {typ} := #[\n  {body}\n]\n\n"


def small_data(n, d):
    text = """import NNINeighborhoods.CoreDefs
set_option maxRecDepth 1000000
set_option maxHeartbeats 2400000
namespace NNINeighborhoods

/- Literal graph data for the finite NNI certificates. -/
"""
    text += array(f"trees{n}", d["trees"])
    text += array(f"neighbors{n}", d["neighbors"])
    for case in d["cases"]:
        i = case["shape_id"]
        text += array(f"labels{i}", case["labels"], False)
        text += (
            f"noncomputable def coreData{i} : FiniteGraphData :=\n"
            f"  ⟨neighbors{n}, {case['source']}, labels{i}⟩\n\n"
        )
    return text + "end NNINeighborhoods\n"


def statements(n, d):
    """The public theorem signatures use the independently computed answers."""
    size = len(d["trees"])
    yield f"universe{n}_insertion", f"trees{n}.toList = insertionTrees {n}"
    yield f"universe{n}_count", f"trees{n}.size = {size}"
    yield f"universe{n}_nodup", f"trees{n}.toList.Nodup"
    for case in d["cases"]:
        i = case["shape_id"]
        yield f"core{i}_rows_exact", f"RowsExact {n} trees{n} coreData{i}"
        yield f"core{i}_certificate", f"RowConditions coreData{i}"
        yield f"core{i}_full_change", (
            f"fullChangeSix trees{n} coreData{i} =\n    {case['full_change']}"
        )
        yield f"core{i}_shape_multiplicity", (
            f"shapeMultiplicity {n} {i} trees{n} =\n    {case['multiplicity']}"
        )
        yield f"core{i}_source_shape", (
            f"\n    coreShape {n} (trees{n}.getD coreData{i}.source []) = {i}"
        )
        if n <= 6:
            yield f"core{i}_diameter_bound", (
                f"\n    ∀ v : Fin coreData{i}.rows.size, "
                f"graphLevel coreData{i} v ≤ {case['diameter_from_source']}"
            )


def theorem(name, target, proof):
    space = "" if target.startswith("\n") else " "
    return f"theorem {name} :{space}{target} := by{proof}\n\n"


def small_proofs(n, d):
    text = f"""import NNINeighborhoods.Core{n}Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 280000
namespace NNINeighborhoods

"""
    for name, target in statements(n, d):
        tactic = ""
        if name.endswith("_rows_exact"):
            tactic = " unfold RowsExact;"
        if name.endswith("_certificate"):
            tactic = " unfold RowConditions;"
        text += theorem(name, target, tactic + " decide +kernel")
    return text + "end NNINeighborhoods\n"


def packed(name, values, width, block):
    """Store fixed-width fields in words selected by a balanced decision tree."""
    assert all(0 <= v < (1 << width) for v in values)
    words = [
        sum(v << (width * i) for i, v in enumerate(values[j:j + block]))
        for j in range(0, len(values), block)
    ]
    for i, v in enumerate(values):
        assert (words[i // block] >> (width * (i % block))) % (1 << width) == v

    def select(start, stop, indent=0):
        if stop == start + 1:
            return hex(words[start])
        m = (start + stop) // 2
        return (
            f"(if j < {m} then\n"
            + " " * (indent + 3) + select(start, m, indent + 1)
            + "\n" + " " * (indent + 2) + "else " + select(m, stop, indent + 1) + ")"
        )

    return (
        f"private def {name}Words (j : ℕ) : ℕ :=\n  {select(0, len(words))}\n\n"
        f"def {name} (i : ℕ) : ℕ := readField {name}Words {width} {block} i\n\n"
    )


def packed_rows(name, rows, width):
    length = len(rows[0])
    assert all(len(row) == length for row in rows)
    assert all(0 <= v < (1 << width) for row in rows for v in row)
    values = [sum(v << (width * i) for i, v in enumerate(row)) for row in rows]
    bits = length * width
    entries = ", ".join(
        f"(w >>> {i * width}) &&& {(1 << width) - 1}" for i in range(length)
    )
    return packed(name + "Word", values, bits, 4096 // bits) + (
        f"def {name} (i : ℕ) : List ℕ :=\n  let w := {name}Word i\n  [{entries}]\n\n"
    )


def large_data(n, d):
    size = len(d["trees"])
    text = """import NNINeighborhoods.TableDefs

namespace NNINeighborhoods

/- Tree clades occupy eight bits, adjacent vertex indices fourteen bits and
distance labels four bits. Each table retains the insertion order. -/
"""
    text += packed_rows(f"treeAt{n}", d["trees"], 8)
    text += packed_rows(f"rowAt{n}", d["neighbors"], 14)
    text += f"def trees{n} : Array (List ℕ) := table {size} treeAt{n}\n\n"
    text += f"def neighbors{n} : Array (List ℕ) := table {size} rowAt{n}\n\n"
    for case in d["cases"]:
        i = case["shape_id"]
        text += packed(f"labelAt{i}", case["labels"], 4, 512)
        text += (
            f"def labels{i} : Array ℕ := table {size} labelAt{i}\n\n"
            f"def coreData{i} : FiniteGraphData :=\n"
            f"  ⟨neighbors{n}, {case['source']}, labels{i}⟩\n\n"
        )
    return text + "end NNINeighborhoods\n"


def inverse(n, trees):
    """Construct a left inverse for the row index using disjoint shifted buckets."""
    modulus, size = {7: (527, 2311), 8: (5003, 22003)}[n]
    keys = [int.from_bytes(bytes(t), "big") for t in trees]
    buckets = defaultdict(list)
    for i, key in enumerate(keys):
        buckets[key % modulus].append((i, (key // modulus) % size))
    table = [None] * size
    shifts = [0] * modulus
    for bucket, group in sorted(buckets.items(), key=lambda item: -len(item[1])):
        assert len({y for _, y in group}) == len(group)
        shift = next(
            s for s in range(size) if all(table[(y + s) % size] is None for _, y in group)
        )
        for i, y in group:
            table[(y + shift) % size] = i
        shifts[bucket] = shift
    for i, key in enumerate(keys):
        assert table[(key // modulus + shifts[key % modulus]) % size] == i
    return (
        packed(f"displace{n}", shifts, 15, 256)
        + packed(f"index{n}", [value or 0 for value in table], 15, 256)
        + f"def recover{n} (t : CoreTree) : ℕ :=\n"
        f"  let k := t.foldl (fun x y => x * 256 + y) 0\n"
        f"  index{n} ((k / {modulus} + displace{n} (k % {modulus})) % {size})\n\n"
    )


def contributions(n, trees, case):
    """Histogram indicators by distance, followed by the shape indicator."""
    source = set(trees[case["source"]])
    for t, label in zip(trees, case["labels"], strict=True):
        disjoint = source.isdisjoint(t)
        yield [int(label == k and disjoint) for k in range(6)] + [
            int(shape_histogram(t, n) == case["shape_id"])
        ]


def large_proofs(n, d, previous):
    p = n - 1
    k = 2 * p - 3
    m = len(previous["trees"])
    size = len(d["trees"])
    assert m * k == size
    cases = {c["shape_id"]: c for c in d["cases"]}
    src = {c: case["source"] for c, case in cases.items()}
    stats = {c: list(contributions(n, d["trees"], case)) for c, case in cases.items()}

    def totals(c, start, count):
        totals = [sum(column) for column in zip(*stats[c][start:start + count])]
        return "!" + str(totals)

    tree = f"treeAt{n}"
    row = f"rowAt{n}"
    parent = f"treeAt{p}"
    text = f"""import NNINeighborhoods.Core{n}Data
import NNINeighborhoods.Core{p}
import NNINeighborhoods.TableChecks

namespace NNINeighborhoods

set_option Elab.async false
set_option maxRecDepth 8000

"""
    if n == 7:
        text += packed_rows(parent, previous["trees"], 8)
        text += f"""private lemma previous6 : table {m} treeAt6 = trees6 := by
  apply Array.ext'
  decide +kernel

"""
    text += inverse(n, d["trees"])
    row_conditions = [
        f"recover{n} ({tree} i) = i",
        f"CorrectRow {n} {size} {tree} {row} i",
        *(f"CorrectLevel {row} {src[c]} labelAt{c} i" for c in cases),
    ]
    text += f"private abbrev Valid{n} (i : ℕ) : Prop :=\n  "
    text += " ∧\n  ".join(row_conditions) + "\n\n"

    def expansions(start, count):
        name = f"expand{n}_{start}_{count}"
        head = (
            f"private lemma {name} : Checked (Expansion {p} {k} {parent} {tree}) "
            f"{start} {count} := by\n"
        )
        if count <= 12:
            return head + "  decide +kernel\n\n", name
        left = count // 2
        a, la = expansions(start, left)
        b, lb = expansions(start + left, count - left)
        return a + b + head + f"  exact checked_join {la} {lb}\n\n", name

    def blocks(start, count):
        step = 64
        name = f"block{n}_{start}_{count}"
        entries = [f"Checked Valid{n} {start} {count}"] + [
            f"Total (contribution {n} {c} {tree} {src[c]} labelAt{c}) "
            f"{start} {count} {totals(c, start, count)}"
            for c in cases
        ]
        head = f"private lemma {name} :\n    " + " ∧\n    ".join(entries) + " := by\n"
        if count <= step:
            return head + "  decide +kernel\n\n", name
        left = step * (((count + step - 1) // step) // 2)
        a, la = blocks(start, left)
        b, lb = blocks(start + left, count - left)

        def bind(side):
            names = [side] + [f"{side}{c}" for c in cases]
            return "⟨" + ", ".join(names) + "⟩"

        result = a + b + head
        result += f"  obtain {bind('l')} := {la}\n  obtain {bind('r')} := {lb}\n"
        joins = [f"total_join l{c} r{c} (by decide +kernel)" for c in cases]
        result += "  exact ⟨checked_join l r,\n    " + ",\n    ".join(joins) + "⟩\n\n"
        return result, name

    expand_proofs, expand_all = expansions(0, m)
    row_proofs, row_all = blocks(0, size)
    text += expand_proofs + row_proofs
    targets = dict(statements(n, d))

    def prove(name, tactic):
        return theorem(name, targets[name], "\n  " + tactic)

    rewrite = ", ← previous6" if n == 7 else ""
    text += prove(
        f"universe{n}_insertion",
        f"rw [insertionTrees, ← universe{p}_insertion{rewrite}]\n"
        f"  exact (insertion_rows {p} {k} {m} {parent} {tree} (checked_all {expand_all})).symm",
    )
    text += prove(f"universe{n}_count", f"exact table_size {size} {tree}")
    text += (
        f"private lemma valid{n} (i : ℕ) (hi : i < {size}) : "
        f"Valid{n} i := checked_all {row_all}.1 i hi\n\n"
    )
    text += prove(
        f"universe{n}_nodup",
        f"exact table_nodup {size} {tree} recover{n} (fun i hi => (valid{n} i hi).1)",
    )
    for i, c in enumerate(cases):
        prefix = f"{n} {size} {tree} {row} {src[c]} labelAt{c}"
        suffix = ".2" * (i + 1) + (".1" if i + 1 < len(cases) else "")
        all_rows = f"(fun i hi => (valid{n} i hi).2.1)"
        results = f"{totals(c, 0, size)} {row_all}{suffix}"
        text += prove(f"core{c}_rows_exact", f"exact rows_exact_of_table {prefix} {all_rows}")
        text += prove(
            f"core{c}_certificate",
            f"exact levels_of_table {prefix}\n"
            f"    (by decide) (by decide +kernel) {all_rows}\n"
            f"    (fun i hi => (valid{n} i hi).2{suffix})",
        )
        text += prove(
            f"core{c}_full_change",
            f"exact table_six {n} {size} {c} {tree} {row} {src[c]} labelAt{c} (by decide)\n"
            f"    {results}",
        )
        text += prove(
            f"core{c}_shape_multiplicity",
            f"exact table_shape {n} {size} {c} {tree} {src[c]} labelAt{c}\n    {results}",
        )
        text += prove(
            f"core{c}_source_shape",
            f"change coreShape {n} ((table {size} {tree}).getD {src[c]} []) = {c}\n"
            f"  rw [table_get {size} {tree} [] {src[c]} (by decide)]\n"
            "  decide +kernel",
        )
    return text + "end NNINeighborhoods\n"


def outputs(data):
    for n, d in data.items():
        if n <= 6:
            yield f"Core{n}Data.lean", small_data(n, d)
            yield f"Core{n}.lean", small_proofs(n, d)
        else:
            yield f"Core{n}Data.lean", large_data(n, d)
            yield f"Core{n}.lean", large_proofs(n, d, data[n - 1])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="report drift without writing")
    parser.add_argument("--output", type=Path, default=BASE / "lean" / "NNINeighborhoods")
    args = parser.parse_args()
    stale = []
    if not args.check:
        args.output.mkdir(parents=True, exist_ok=True)
    for name, source in outputs(get_data()):
        path = args.output / name
        if path.exists() and path.read_bytes() == source.encode():
            continue
        if args.check:
            stale.append(name)
        else:
            path.write_text(source)
    if stale:
        raise SystemExit("Core modules differ from the NNI oracle: " + ", ".join(stale))
    print("Core modules match the NNI oracle.")


if __name__ == "__main__":
    main()
