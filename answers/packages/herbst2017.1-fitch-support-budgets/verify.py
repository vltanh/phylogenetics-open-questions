"""Compare inverse cutoffs to the forward recurrence and literal labelled Fitch messages."""
from budgets import alphabet_tail, cutoffs, dyadic_depth


def forward(states, height):
    costs = [1]
    for h in range(1, height + 1):
        costs.append(min(costs[max(0, h-i)] + costs[max(0, h-(states+1-i))]
                         for i in range(1, states + 1)))
    return costs


def labelled(states, height):
    # Mask bit zero represents the prescribed root state. Each dictionary entry
    # is the minimum number of supporting tips over all colourings with that mask.
    row = {1 << i: int(i == 0) for i in range(states)}
    costs = [row[1]]
    for _ in range(height):
        new = {}
        for a, x in row.items():
            for b, y in row.items():
                mask = (a & b) or (a | b)
                if mask not in new or x + y < new[mask]:
                    new[mask] = x + y
        row = new
        costs.append(row[1])
    return costs


def main():
    for states in range(1, 66):
        heights = cutoffs(states, 128)
        costs = forward(states, heights[-1] + 1)
        for k, h in enumerate(heights, 1):
            assert costs[h] <= k < costs[h+1]
            if states % 2 == 0:
                p = states // 2
                ell = dyadic_depth(k)
                assert (p * ell).__floor__() <= h <= ((2*p+1) * ell / 2).__floor__()
        if states <= 8:
            last = min(9, len(costs)-1)
            assert labelled(states, last) == costs[:last+1]
        if states % 2 == 0:
            p = states // 2
            assert heights[:6] == [0, p, (3*p+1)//2, 2*p, (9*p+3)//4, (5*p+1)//2]
    for k in range(1, 11):
        modulus = 2 ** (k-1)
        for residue in range(1, modulus+1):
            line = alphabet_tail(k, residue)
            assert line.slope == modulus * dyadic_depth(k)
            start = (2*residue+1)*(k-1)+1
            def value(t):
                return cutoffs(2*(residue+modulus*t), k)[-1]
            at_start = value(start)
            slope = value(start+1) - at_start
            assert slope == line.slope and at_start == slope*start+line.intercept
            for t in [start+2, start+137, 10**40+start]:
                assert value(t) == at_start + (t-start)*slope
            for t in [line.start, line.start+1, line.start+17]:
                p = residue + modulus*t
                assert cutoffs(2*p, k)[-1] == line.slope*t+line.intercept
    print("All 8,320 inverse cutoffs agree with the forward recurrence.")
    print("Literal Fitch subsets agree on alphabets 1–8 through the tested heights.")
    print("All 1,023 congruence classes for budgets 1–10 passed the affine-tail checks.")


if __name__ == "__main__":
    main()
