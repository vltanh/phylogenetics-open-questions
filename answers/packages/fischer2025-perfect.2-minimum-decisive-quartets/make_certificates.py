"""Regenerate the numerical data and theorem declarations in SmallExamples.lean."""

from itertools import combinations
from pathlib import Path

from verify import examples, six_minimum


def anchor_proof(n, edges, indices, colors):
    """One byte per tree node. A leaf gives an edge already carrying all colors."""
    forbidden = [{} for _ in range(n)]
    for edge in edges:
        seen = {colors[x] for x in edge if x in colors}
        if len(seen) == 4:
            return bytes([indices[edge]])
        unassigned = [x for x in edge if x not in colors]
        if len(unassigned) == 1 and len(seen) == 3:
            forbidden[unassigned[0]][6 - sum(seen)] = indices[edge]
    vertex = max((v for v in range(n) if v not in colors), key=lambda v: len(forbidden[v]))
    children = []
    for color in range(4):
        if color in forbidden[vertex]:
            children.append(bytes([forbidden[vertex][color]]))
        else:
            children.append(anchor_proof(n, edges, indices, colors | {vertex: color}))
    offsets = [sum(map(len, children[:i])) for i in (1, 2, 3)]
    return bytes([200 + vertex]) + b"".join(x.to_bytes(2, "little") for x in offsets) + b"".join(children)


def quad(q):
    return "⟨" + ",".join(map(str, q)) + "⟩"


def generate():
    output = ["""module

public import FiniteCertificates

/-! Explicit quartet families and certificates. Regenerate with make_certificates.py.
    Each hexadecimal numeral encodes a preorder search tree, least significant byte first. -/
@[expose] public section
namespace MinimumDecisive.Examples
open Certificate Finset
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
"""]
    families = examples() | {6: six_minimum()}
    for n in sorted(families):
        edges = sorted(tuple(v for v in range(n) if mask & (1 << v)) for mask in families[n])
        indices = {edge: i for i, edge in enumerate(edges)}
        output.append(f"\ndef blocks{n} : Array Quad := #[\n  " +
                      ",\n  ".join(", ".join(quad(q) for q in edges[i:i + 6])
                                  for i in range(0, len(edges), 6)) + "]\n")
        anchors = sorted(combinations(range(n), 4), key=lambda q: q[::-1])
        chunks = []
        for start in range(0, len(anchors), 24):
            name = f"rows{n}_{start // 24}"
            chunks.append(name)
            rows = []
            for q in anchors[start:start + 24]:
                wire = anchor_proof(n, edges, indices, dict(zip(q, range(4))))
                rows.append(f"({quad(q)}, 0x{int.from_bytes(wire, 'little'):x})")
            output.append(f"\nprivate def {name} : List (Quad × Nat) := [\n  " +
                          ",\n  ".join(rows) + "]\n")
            output.append(f"private theorem {name}_ok : {name}.all (approves blocks{n}) = true := by decide +kernel\n")
        # Private rows are usable only through proofs, so keep the aggregate private too.
        outrows = " ++ ".join(chunks)
        output.append(f"\nprivate def rows{n} := {outrows}\n")
        output.append(f"\ntheorem tight{n} : Tight 4 (range {n}) (family blocks{n}) := by\n"
                      f"  apply tight_of_certificates blocks{n} rows{n}\n"
                      f"  · apply covers_of_order; decide +kernel\n")
        if len(chunks) == 1:
            output.append(f"  · exact {chunks[0]}_ok\n")
        else:
            output.append("  · simp only [rows" + str(n) + ",List.all_append," +
                          ",".join(c + "_ok" for c in chunks) + "]; rfl\n")
        output.append(f"\ntheorem size{n} : (family blocks{n}).card = {len(edges)} := by decide +kernel\n"
                      f"theorem uniform{n} : family blocks{n} ⊆ (range {n}).powersetCard 4 := by apply uniform_of_check; decide +kernel\n")
        if n not in (6, 8):
            output.append(f"\ntheorem minimum{n} {{E : Finset (Finset Nat)}} "
                          f"(u : E ⊆ (range {n}).powersetCard 4)\n"
                          f"    (h : Tight 4 (range {n}) E) : {len(edges)} ≤ E.card := by\n"
                          "  have count := four_lower u h\n  rw [card_range] at count\n  omega\n")
    output.append("\nend MinimumDecisive.Examples\n")
    Path(__file__).with_name("SmallExamples.lean").write_text("".join(output))


if __name__ == "__main__":
    generate()
