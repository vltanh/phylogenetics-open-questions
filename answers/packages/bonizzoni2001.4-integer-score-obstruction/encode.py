"""Encode binary words with repeated position markers for metric SP alignment."""

import json
import sys


def pack(words, copies, diameter=1):
    """Use the padded alignment upper bound for the ordered pair cost."""
    if not words or any(set(w) - set("ab") for w in words):
        raise ValueError("Expected a nonempty list of binary words over a and b")
    if copies < 1 or diameter < 1:
        raise ValueError("Expected positive integers for copies and scaled diameter")
    length = max(map(len, words))
    q = max(1, length, 2 * diameter * len(words)**2 * length)
    bits = copies.bit_length()
    width = 12*q
    pad = "#" * width
    marks = []
    for j in range(copies+1):
        label = format(j, f"0{bits}b")
        code = "".join(("a" if bit == "0" else "b") * width for bit in label)
        marks.append(pad + code + pad)
    return [w.join(marks) for w in words]


if __name__ == "__main__":
    json.dump(pack(**json.load(sys.stdin)), sys.stdout)
    print()
