# Network examples and output

Use [bound.py](../checks/bound.py) on a JSON object with the following fields.

| Field | Meaning |
| --- | --- |
| `root` | The unique vertex with no incoming arcs |
| `arcs` | A list of ordered pairs of vertex names |
| `leaves` | The distinct taxon names, exactly the sinks |
| `gene` | A taxon name or a list of two gene subtrees |

Vertex names are nonempty strings. The graph must be acyclic and have no duplicate arcs. The binary case uses the sibling criterion. For larger outdegrees the program tests reachability after deleting all departures except the given one. A tip label may occur repeatedly or be absent from the gene tree. A singleton network has no arcs and its root is its sole taxon.

The [example](../checks/network.json) is the network in Figure 1(a) of the [manuscript](paper.pdf). Running `python3 -B checks/bound.py checks/network.json` gives the following information.

| Output | Meaning |
| --- | --- |
| `lower_bound` | Minimum scenario charge minus the gene edge count |
| `can_prune` | Vertices which some switching can remove by pruning unlabelled sinks |
| `can_suppress` | Vertices which some switching can leave live with just one active child |
| `later_charges` | Each arc and the flag for a visit after the first step |
| `trace.image` | Images of the gene vertices in left-to-right postorder, indexed from zero |
| `trace.edges` | Paths for gene edges, with both endpoints included |
| `trace_certificate` | A switching witness or a taxon unreachable after enforcing this trace at its score |

A path containing only the starting vertex is empty and contributes minus one to the signed score. The two removal lists describe possibilities for individual vertices. They may overlap. Neither asserts that a single switching realizes the whole list.

When `trace_certificate.exact` is true, `parent` lists a selected predecessor of every nonroot vertex. The fields `pruned`, `suppressed` and `retained` describe this witness. When false, the trace at this score would require a forbidden incoming choice or a forbidden extra branch. Different optimal traces may pass. The program does not enumerate ties.

Use [solver.py](../checks/solver.py) for prescribed pruning. The input has the same network fields and a `forbidden` list in place of `gene`. The [cubic example](../checks/example.json) requests pruning of the attachment `v:0`. A successful switching may prune extra vertices. Failure returns the reached set and a missing taxon.
