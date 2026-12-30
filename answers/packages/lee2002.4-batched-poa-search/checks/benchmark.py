"""Deterministic work comparison for two small BAliBASE 3.0 panels."""

import hashlib
import json
import sys
import tarfile
from pathlib import Path
from xml.etree import ElementTree

from batch_poa import (
    from_aligned_rows,
    identity_profiles,
    local_best_by_endpoint,
    quotient,
    search,
)

ARCHIVE_HASH = "5378cf4e2e0741f788a0175d4fcb78c54387102b243e8de16c5e2cafed928190"
GAPS = (4, 1, 4, 1)


def read_family(tar, name):
    with tar.extractfile(name) as stream:
        root = ElementTree.parse(stream)
    return tuple(
        "".join(record.text.split()).upper()
        for record in root.findall(".//sequence/seq-data")
    )


def measure(tar, panel):
    names = [f"bb3_release/RV1{panel}/BBS1{panel}{i:03}.xml" for i in range(1, 7)]
    families = [read_family(tar, name) for name in names]
    alphabet = sorted(set("".join(row for family in families for row in family)) - {"-", "."})
    profiles = identity_profiles(alphabet)
    words = [
        tuple(alphabet.index(c) for c in family[0] if c not in "-.")
        for family in families
    ]
    training = [family[1:] for family in families]
    graphs = [from_aligned_rows(rows, profiles) for rows in training]
    forward = quotient(graphs)
    reverse = quotient([graph.reverse() for graph in graphs])
    single = [quotient([graph]) for graph in graphs]
    for query in words:
        expected = {
            f: max(local_best_by_endpoint(graph, query, GAPS), default=0)
            for f, graph in enumerate(graphs)
        }
        assert search(forward, query, GAPS) == expected
        assert search(reverse, query[::-1], GAPS) == expected
    row_lengths = [sum(c not in "-." for c in row) for rows in training for row in rows]
    return {
        "panel": f"RV1{panel}",
        "families": names,
        "training_rows": len(row_lengths),
        "queries": len(words),
        "compared_family_scores": len(graphs) * len(words),
        "row_vertices_plus_edges": sum(2 * length - int(length > 0) for length in row_lengths),
        "separate_graph_vertices_plus_edges": sum(graph.work_size() for graph in graphs),
        "separate_quotients_vertices_plus_edges": sum(batch.graph.work_size() for batch in single),
        "batch_forward_vertices_plus_edges": forward.graph.work_size(),
        "batch_reverse_vertices_plus_edges": reverse.graph.work_size(),
        "forward_family_memberships_before_pooling": sum(map(len, forward.representatives)),
        "reverse_family_memberships_before_pooling": sum(map(len, reverse.representatives)),
        "forward_family_postings": sum(map(len, forward.postings)),
        "reverse_family_postings": sum(map(len, reverse.postings)),
    }


if __name__ == "__main__":
    archive = Path(sys.argv[1])
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_HASH:
        raise ValueError("Unexpected release archive checksum")
    with tarfile.open(archive) as source:
        print(json.dumps([measure(source, 1), measure(source, 2)], indent=2))
