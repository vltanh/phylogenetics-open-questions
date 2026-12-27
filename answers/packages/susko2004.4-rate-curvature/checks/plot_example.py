#!/usr/bin/env python3
"""Plot the paper's exact two-rate example; this illustration is not a proof."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
a, b, p, beta = .1, 2., 10. / 19., 1.
z0, delta = (1. - p) / p, b - a
K = beta * delta**2 - 2. * a * b
D = K**2 - 4. * a*a * b*b
zlo, zhi = (K - np.sqrt(D)) / (2.*b*b), (K + np.sqrt(D)) / (2.*b*b)
t1, t2 = np.log(z0 / zhi) / delta, np.log(z0 / zlo) / delta

def curves(t):
    u, v = p*np.exp(-a*t), (1.-p)*np.exp(-b*t)
    lap = u + v
    m1, m2 = a*u+b*v, a*a*u+b*b*v
    distance = beta*(lap**(-1./beta)-1.)
    curvature = lap**(-1./beta)*((beta+1.)*m1*m1-beta*lap*m2)/(beta*lap*lap)
    return distance, curvature

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.labelcolor": "#253141", "text.color": "#253141"})
fig, ax = plt.subplots(1, 2, figsize=(9., 3.15), constrained_layout=True)
t = np.linspace(0., 4., 900)
g, _ = curves(t)
ax[0].plot(t, t, color="#8591a2", linestyle="--", linewidth=1.3, label="Correct distance $t$")
ax[0].plot(t, g, color="#136f83", linewidth=2., label="Gamma-fitted distance $g(t)$")
ax[0].set(xlabel="True spectral distance $t$", ylabel="Fitted distance", xlim=(0, 4), ylim=(0, 4.1))
ax[0].legend(frameon=False, fontsize=8, loc="upper left")
ax[0].grid(alpha=.15)

tc = np.geomspace(.002, 4., 1200)
_, curv = curves(tc)
ax[1].set_xscale("log")
for lo, hi, color in [(.002,t1,"#dceee9"),(t1,t2,"#f4e5df"),(t2,4.,"#dceee9")]:
    ax[1].axvspan(lo, hi, color=color, alpha=.7, linewidth=0)
ax[1].plot(tc, curv, color="#283c68", linewidth=1.8)
ax[1].axhline(0, color="#7b8696", linewidth=.8)
for x, label, align in [(t1, f"$t_1={t1:.4f}$", "left"), (t2, f"$t_2={t2:.4f}$", "right")]:
    ax[1].axvline(x, color="#8a6b5b", linewidth=.8, linestyle=":")
    ax[1].annotate(label, xy=(x,0), xytext=(4 if align=="left" else -4,10),
                   textcoords="offset points", ha=align, fontsize=8)
ax[1].set(xlabel="True distance $t$ (log scale)", ylabel="Curvature $g''(t)$", xlim=(.002,4))
ax[1].grid(alpha=.15, which="major")
fig.savefig(ROOT / "docs" / "curvature-example.pdf", bbox_inches="tight")
fig.savefig(ROOT / "docs" / "curvature-example.png", dpi=180, bbox_inches="tight")
print(f"Curvature changes at t1={t1:.12g}, t2={t2:.12g}")
