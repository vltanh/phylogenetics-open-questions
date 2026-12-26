"""Generate the kernel-checked joins and hierarchy blocks from the exact finite enumeration."""

from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / 'lean/PurvisConsensus'

def tree_paths(values, code=1, depth=0):
    if not values:
        return {}
    if len(values) == 1:
        return {values[0]: code}
    middle = len(values) // 2
    left = tree_paths(values[:middle], code + (1 << depth), depth + 1)
    right = tree_paths(values[middle:], code + (2 << depth), depth + 1)
    return left | right

def join_row(families, a, b):
    result = a | b
    indices = tree_paths(families(result))
    rows = []
    for h in families(a):
        row = []
        for k in families(b):
            closed = h | k
            retained = closed | {result} if result != 63 else closed
            row.append(f"({indices[closed]}, {indices[retained]})")
        rows.append("[" + ", ".join(row) + "]")
    return f"(({a}, {b}), [" + ",\n      ".join(rows) + "])"

def header(*imports):
    return (
        "\n".join("import PurvisConsensus." + name for name in imports)
        + "\n\n-- Generated verification declarations. The kernel checks each certificate block.\n"
          "namespace PurvisConsensus\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
    )

def write(dest, body, check):
    dest = LEAN / (dest + ".lean")
    if check:
        assert dest.read_text() == body, dest
    else:
        dest.write_text(body)

def join_groups(families):
    pairs = []
    cost = 0
    for a in range(1, 64):
        for b in range(1, 64):
            if a & b:
                continue
            weight = len(families(a)) * len(families(b))
            if pairs and cost + weight > 256:
                yield pairs
                cost, pairs = 0, []
            cost += weight
            pairs.append((a, b))
    if pairs:
        yield pairs

def generate_joins(families, check):
    groups = list(join_groups(families))
    module_names = []
    counts = []
    for first in range(0, len(groups), 4):
        module = f"JoinChecks{first // 4:02}"
        module_names.append(module)
        source = header("CheckPrimitives")
        for ix, group in enumerate(groups[first:first+4], start=first):
            counts.append(ix)
            data = ",\n    ".join(join_row(families, a, b) for a, b in group)
            source += (
                f"def joinRows{ix:02} : List JoinRow :=\n  [ {data} ]\n\n"
                f"theorem joinRowsChecked{ix:02} : joinRows{ix:02}.all checkJoinRow = true := by\n"
                "  decide +kernel\n\n"
            )
        write(module, source + "end PurvisConsensus\n", check)

    combine = header(*module_names)
    combine += "def joinRows : List JoinRow :=\n" + " ++\n".join(f"  joinRows{ix:02}" for ix in counts)
    combine += "\n\ntheorem joinRows_cover : joinRows.map Prod.fst = disjointPairs := by\n  decide +kernel\n"
    combine += "\ntheorem joinRows_verified : joinRows.all checkJoinRow = true := by\n"
    combine += "  simp only [joinRows, List.all_append, Bool.and_self,\n"
    combine += "    " + ",\n    ".join(", ".join(f"joinRowsChecked{i:02}" for i in counts[n:n+4])
                                      for n in range(0, len(counts), 4)) + "]\n\n"
    write("JoinChecks", combine + "end PurvisConsensus\n", check)
    print(f"{len(groups)} join checks across {len(module_names)} modules")

def generate_scores(families, check):
    stride = 16
    names = []
    offsets = list(range(0, len(families(63)), stride))
    for first in range(0, len(offsets), 12):
        module = f"FamilyChecks{first // 12:02}"
        names.append(module)
        source = header("CheckPrimitives")
        for offset in offsets[first:first+12]:
            source += (
                f"theorem familyRowsChecked{offset:04} :\n"
                f"    (((familyTable 63).drop {offset}).take {stride}).all checkFamily = true := by\n"
                "  decide +kernel\n\n"
            )
        write(module, source + "end PurvisConsensus\n", check)

    combine = header(*names)
    combine += "theorem familyRows_verified : (familyTable 63).all checkFamily = true := by\n"
    combine += "  change ((familyTable 63).drop 0).all checkFamily = true\n"
    for offset in offsets:
        combine += f"  apply checkChunk {offset} {stride} familyRowsChecked{offset:04}\n"
    combine += "  decide +kernel\n\n"
    write("FamilyChecks", combine + "end PurvisConsensus\n", check)
    print(f"{len(offsets)} family checks across {len(names)} modules")

def synchronize(families, check):
    generate_joins(families, check)
    generate_scores(families, check)
