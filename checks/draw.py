"""Emit a labelled planar network and its integer drawing from a boundary order."""
import argparse
import json
from planar import interval_network

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("labels",nargs="+",help="distinct labels in boundary order")
    order = parser.parse_args().labels
    positions,arcs,leaves = interval_network(order)
    ids = {v:k for k,v in enumerate(positions)}
    print(json.dumps({"vertices":[{"id":ids[v],"x":x,"y":y} for v,(x,y) in positions.items()],
                      "arcs":[[ids[u],ids[v]] for u,v in arcs],
                      "leaves":{label:ids[v] for label,v in leaves.items()}}))
