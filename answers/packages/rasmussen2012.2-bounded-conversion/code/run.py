"""Evaluate a neutral ancestor-count conversion bridge encoded in JSON."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random

from bridge import Epoch, conditional, probability
from sample import sample


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model",type=Path)
    parser.add_argument("--tolerance",type=F,default=F(1,10**10))
    parser.add_argument("--sample",action="store_true")
    parser.add_argument("--seed",type=int)
    args = parser.parse_args()
    data = json.loads(args.model.read_text())
    initial = tuple(data["initial"])
    epochs = [Epoch(F(e["duration"]),tuple(map(F,e["coalescence_per_pair"])),
                    tuple(tuple(map(F,row)) for row in e["migration"]),tuple(e["destination"]),
                    tuple(e["founder_limits"])) for e in data["epochs"]]
    for raw,epoch in zip(data["epochs"],epochs,strict=True):
        species = raw.get("species")
        if species is not None:
            if len(species)!=len(epoch.per_pair) or any(
                rate and species[i]!=species[j] for i,row in enumerate(epoch.migration)
                for j,rate in enumerate(row)
            ):
                parser.error("conversion jumps must remain within one species")
    lo,hi = probability(initial,epochs,args.tolerance)
    output = {"acceptance_interval":[str(lo),str(hi)],
              "acceptance_decimal":[float(lo),float(hi)]}
    if "terminal_total" in data:
        target = data["terminal_total"]
        a,b = conditional(initial,epochs,lambda x: sum(x)==target,args.tolerance)
        output["conditional_event_interval"] = [str(a),str(b)]
        output["conditional_event_decimal"] = [float(a),float(b)]
    if args.sample:
        history,older = sample(initial,epochs,Random(args.seed),args.tolerance)
        output["ordered_history"] = history
        output["oldest_lineages"] = [[sorted(line) for line in deme] for deme in older]
    print(json.dumps(output,indent=2))


if __name__=="__main__":
    main()
