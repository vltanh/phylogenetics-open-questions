"""Plot paired total reconstruction ratios, with interpolated IQRs as error bars."""
import csv
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

root = Path(__file__).resolve().parent
with (root/"data/summary.csv").open() as f:
    data = list(csv.DictReader(f))
fig, axes = plt.subplots(1,3,figsize=(8.2,2.7),layout="constrained",sharey=True)
for ax,family,title in zip(axes,["reduced-chain","diamond-chain","mixed"],
                           ["Reduced theta chain","Two-taxon diamond chain","Four-taxon mixed tree"]):
    rows = [r for r in data if r["family"]==family]
    for mode,color,marker,name in [("O","#134983","o","Expanded"),("H","#a43d11","s","Histogram")]:
        key = f"recon_{mode}_"
        med = [float(r[key+"median"]) for r in rows]
        minus = [v-float(r[key+"q25"]) for v,r in zip(med,rows)]
        plus = [float(r[key+"q75"])-v for v,r in zip(med,rows)]
        ax.errorbar([int(r['size']) for r in rows],med,[minus,plus],color=color,marker=marker,
                    capsize=2,linewidth=1.2,markersize=3.7,label=name)
    ax.axhline(1,color="0.5",linewidth=.7,linestyle="--")
    ax.set_yscale("log")
    ax.set_ylim(.83,70)
    ax.set_xticks([int(r['size']) for r in rows])
    ax.set_title(title,fontsize=9)
    ax.set_xlabel("Number of blobs",fontsize=9)
    ax.set_yticks([1,2,5,10,20,50],labels=["1","2","5","10","20","50"])
    ax.tick_params(labelsize=8)
axes[0].set_ylabel("Time / extrema time",fontsize=9)
axes[0].legend(fontsize=8,frameon=False)
fig.savefig(root/"data/ratios.pdf")
