from suspension import example, full_dp, scan


def run():
    totals = []
    for m in (1, 2, 3, 4, 6):
        instance = example(m)
        n = instance.n
        L = instance.middle
        w = [instance.gap(j) for j in range(n + 1)]
        D = full_dp(instance)
        assert all(0 < (w[j + 1] - w[j]) < (w[j] - w[j - 1]) for j in range(1, n))
        assert all(v > 0 for v in instance.subs)
        assert set(instance.subs)=={96*m*m,128*m*m,8192*m*m}
        probes = []
        for strict, eager in (
            (False, False),
            (True, False),
            (False, True),
            (True, True),
        ):
            total = 0
            for i in range(10 * m, 11 * m + 1):
                row = D[i]
                obs = scan(row, w, strict_wake=strict, eager=eager)
                assert obs == scan(
                    row, w, strict_wake=strict, eager=eager, quadratic=True
                )
                T = 14 * m - i
                for j, (minimum, seen, winner, wakes) in obs.items():
                    exact = min(row[h] + w[j - h] for h in range(j))
                    assert exact == minimum, (m, i, j, exact, minimum)
                    if j == L + 1:
                        assert winner == L
                    if L < j <= 9 * m:
                        assert D[i][j] == row[L] + w[j - L], (i, j)
                    if 8 * m <= j <= 9 * m and not eager:
                        assert winner == L and set(range(L - 1)) <= seen
                        total += len(seen)
                    if j <= L and eager:
                        assert set(range(j - 1)) <= seen
                        total += len(seen)
                for h in range(L + 1):
                    S = (2 * instance.slope - 28 * m) * h - (
                        instance.shock if h == L else 0
                    )
                    assert row[h] == S + w[i - h]
                for h in range(L):
                    if h + 2 <= L:
                        assert obs[h + 2][3][h] == T + 2 * h + 1 + int(strict), (
                            i,
                            h,
                            T,
                            obs[h + 2][3],
                        )
            probes.append(total)
        totals.append((m, *probes))
    print("scale, lazy tie/strict rectangle probes, eager tie/strict early probes:")
    for t in totals:
        print(*t)


if __name__ == "__main__":
    run()
