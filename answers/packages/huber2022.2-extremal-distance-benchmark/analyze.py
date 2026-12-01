"""Regenerate the per-graph summaries and two camera-ready manuscript tables."""
import argparse
import csv
from itertools import groupby
from pathlib import Path
from statistics import median, quantiles

MODES = ("extrema", "histogram", "occurrences")
SHORT = ("E","H","O")
FAMILIES = dict(tree="Tree", **{"single-theta": "Theta", "reduced-chain": "Theta chain",
                               "diamond-chain":"Diamond chain", "mixed":"Mixed"})
def summarize(folder):
    with (folder/"trials.csv").open() as f:
        trials = list(csv.DictReader(f))
    with (folder/"cases.csv").open() as f:
        cases = {(r["family"],r["size"]):r for r in csv.DictReader(f)}
    rows = []
    for (family,size),group in groupby(trials,key=lambda r:(r['family'],r['size'])):
        by_rep = {}
        for row in group:
            by_rep.setdefault(int(row["replicate"]),{})[row["mode"]] = row
        assert len(by_rep)==12 and all(set(rep)==set(MODES) for rep in by_rep.values())
        result = dict(family=family,size=int(size))
        phases = ("encode","recon","update","select","assembly")
        for phase in phases:
            for mode,s in zip(MODES,SHORT):
                result[f"{phase}_{s}_ms"] = median(int(v[mode][phase+"_ns"]) for v in by_rep.values())/1e6
                if s != "E":
                    ratios=[int(v[mode][phase+"_ns"])/int(v["extrema"][phase+"_ns"]) for v in by_rep.values()]
                    lower,_,upper=quantiles(ratios,method="inclusive")
                    for a,value in [("median",median(ratios)),("q25",lower),("q75",upper)]:
                        result[f"{phase}_{s}_{a}"]=value
        rows.append(result)
    with (folder/"summary.csv").open("w", newline="") as out:
        writer=csv.DictWriter(out,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    ends={fam:max(r["size"] for r in rows if r["family"]==fam) for fam in FAMILIES}
    def ratio(r,key):
        return f'{r[key+"_median"]:.2f} [{r[key+"_q25"]:.2f}, {r[key+"_q75"]:.2f}]'
    with (folder/"results.tex").open("w") as out, (folder/"setup.tex").open("w") as setup:
        for r in rows:
            fam,size=r["family"],r["size"]
            if size!=ends[fam]:
                continue
            k=cases[fam,str(size)]
            title=f'{FAMILIES[fam]} ({size})'
            print(" & ".join([title,f'{r["recon_E_ms"]:.3f}', ratio(r,"recon_H"),ratio(r,"recon_O"),
                              f'{r["update_H_median"]:.2f}',f'{r["update_O_median"]:.2f}'])+r" \\",file=out)
            print(" & ".join([title,k["total_occ"],k["input_bins"],f'{int(k["factors_ns"])/1e6:.2f}',
                              *(f'{r["encode_"+s+"_ms"]:.3f}' for s in SHORT)])+r" \\",file=setup)
        for target in (out,setup):
            print(r"\bottomrule",file=target)
    return rows

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--data",type=Path,default=Path("data"))
    args=parser.parse_args()
    summarize(args.data)
