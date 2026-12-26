"""Exercise topology moves, shared transfers and the family-specific restriction."""

import json
from pathlib import Path

from search import RankedTree, dlt, search, tree

genes = json.loads(Path(__file__).with_name("example.json").read_text())
result = search(genes)
assert result["score"] == 1
assert len(result["transfers"]) == 1
backbone = RankedTree(result["tree"])
graph, root = backbone.host(result["transfers"], {"a", "b", "c"})
assert sum(dlt.score(tree(g), graph, root) for g in genes) == result["score"]
assert search(genes, transfers=0)["score"] > result["score"]
# On the majority-incompatible initial backbone only a topology move attains zero.
assert search([[["a", "c"], "b"]], transfers=0, rounds=2)["score"] == 0
assert search([[["a", "c"], "b"]], transfers=0, rounds=0)["score"] > 0
for taxon in "abc":
    graph, root = backbone.host(result["transfers"], {taxon})
    assert graph == {root: taxon}
    assert dlt.score((taxon, taxon), graph, root) == 1
print("Shared transfer, topology move, restricted species sets and repeated labels passed.")
