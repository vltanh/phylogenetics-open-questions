#!/usr/bin/env python3
"""Numerical illustration of the certified real formulas; not a float proof."""
import argparse
import json
import math


def dispersion(birth, death, time):
    if birth < 0 or death < 0 or time < 0:
        raise ValueError("Rates and time must be nonnegative.")
    if birth == death:
        return 2 * birth * time
    return -(birth + death) / (birth - death) * math.expm1(-(birth - death) * time)


def probabilities(M1, M2, M3, tau):
    if not (0 < M1 <= M3 and M2 > 0 and tau >= 0):
        raise ValueError("Expected positive nonnegative-count moments and dispersion.")
    discordant = (M3 - M1) / (3 * (M3 + tau * M2))
    return {"AB": 1 - 2 * discordant, "AC": discordant, "BC": discordant,
            "signal": 1 - 3 * discordant, "dispersion": tau}


def recover(M1, M2, M3, signal, birth, death):
    if not (birth >= 0 and death >= 0 and birth + death > 0):
        raise ValueError("Known rates must be nonnegative and have positive sum.")
    if not (0 < M1 < M3 and M2 > 0):
        raise ValueError("The ancestral moments must be positive and nondegenerate.")
    if not (M1 / M3 <= signal < 1):
        raise ValueError("Signal is outside the nonnegative-dispersion range.")
    tau = (signal * M3 - M1) / (M2 * (1 - signal))
    if birth == death:
        time = tau / (2 * birth)
    else:
        z = (birth - death) * tau / (birth + death)
        if z >= 1:
            raise ValueError("Signal is outside the finite-time birth-death range.")
        time = -math.log1p(-z) / (birth - death)
    return {"dispersion": tau, "time": time}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--moments", type=float, nargs=3, required=True, metavar=("M1", "M2", "M3"))
    parser.add_argument("--birth", type=float, required=True)
    parser.add_argument("--death", type=float, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--time", type=float)
    mode.add_argument("--signal", type=float)
    args = parser.parse_args()
    if args.time is not None:
        out = probabilities(*args.moments, dispersion(args.birth, args.death, args.time))
    else:
        out = recover(*args.moments, args.signal, args.birth, args.death)
    print(json.dumps(out, indent=2))
