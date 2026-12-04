from math import exp, fsum, log
from pathlib import Path
import re


MODELS = {
    "EX_EHO+G4": 24,
    "EX_EHO+R4": 24,
    "UL3+R4": 12,
    "LG4X": 4,
}


def verify(model, count):
    values = []
    max_error = 0.0
    for line in Path(f"{model}.sitelh").read_text().splitlines():
        if not line or not line[0].isdigit():
            continue
        site, total, *components = line.split()
        if int(site) != len(values) + 1 or len(components) != count:
            raise ValueError(f"{model} has unexpected site or category columns")
        site_log = float(total)
        logs = list(map(float, components))
        peak = max(logs)
        combined = peak + log(fsum(exp(value - peak) for value in logs))
        max_error = max(max_error, abs(combined - site_log))
        values.append(site_log)

    report = Path(f"{model}.iqtree").read_text()
    match = re.search(r"Log-likelihood of the tree: (-?[0-9.]+)", report)
    if match is None:
        raise ValueError(f"{model} has no tree log likelihood")
    overall = float(match[1])
    rounding = 0.5e-4
    if len(values) != 200 or max_error > 2 * rounding + 1e-9:
        raise ValueError(f"{model} does not reproduce the site likelihoods")
    if abs(fsum(values) - overall) > (len(values) + 1) * rounding + 1e-9:
        raise ValueError(f"{model} does not reproduce the overall likelihood")
    print(f"{model} {len(values)} sites × {count} terms, maximum error {max_error:.2g}")


if __name__ == "__main__":
    for model, count in MODELS.items():
        verify(model, count)
