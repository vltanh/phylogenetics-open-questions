"""Synthetic checks for circular subtree-diversity reconstruction."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random

from subtree_net import (
    binomial, canonical, crosses, fit_noisy, mask_of, members, multiplier,
    ordered_splits, project, reconstruct, undo_projection, values_for_order,
)


def direct_table(n, m, weights):
    return {
        subset: sum(w for split, w in weights.items() if crosses(subset, split))
        for subset in map(mask_of, combinations(range(n), m))
    }


def check_circular_tables():
    rng = Random(420165)
    count = 0
    for n in range(4, 11):
        full = (1 << n)-1
        for m in range(2, n):
            for instance in range(12):
                order = list(range(n))
                rng.shuffle(order)
                weights = {}
                expected = {}
                invisible_mass = 0
                for i, j, split in ordered_splits(order):
                    split = canonical(split, full)
                    raw = rng.randint(0, 4) if instance % 2 else max(0, rng.randint(-9, 4))
                    weight = Q(raw, rng.randint(1, 5))
                    if weight:
                        weights[split] = weight
                        if multiplier(n, m, j-i):
                            expected[split] = weight
                        else:
                            invisible_mass += weight
                for taxon in range(n):
                    if invisible_mass:
                        split = canonical(1 << taxon, full)
                        expected[split] = expected.get(split, 0)+invisible_mass/m
                table = direct_table(n, m, weights)
                assert dict(values_for_order(order, m, weights)) == table, (n, m, instance)
                assert undo_projection(m, order, project(n, table)) == expected, (n, m, instance)
                recovered_order, recovered_weights = reconstruct(n, m, table)
                assert sorted(recovered_order) == list(range(n)), (n, m, instance)
                assert recovered_weights == expected, (n, m, instance)
                count += 1
    return count


def check_invisible_ambiguity():
    count = 0
    for n in range(4, 11):
        for m in range(2, n):
            if n >= 2*m-1:
                continue
            full = (1 << n)-1
            split = mask_of(range(n//2))
            invisible = direct_table(n, m, {split: m})
            pendants = {canonical(1 << i, full): 1 for i in range(n)}
            assert invisible == direct_table(n, m, pendants)
            _, weights = reconstruct(n, m, invisible)
            assert weights == pendants
            count += 1
    return count


def check_projection_kernel():
    n, m = 7, 4
    baseline = direct_table(n, m, {1 << i: Q(1) for i in range(n)})
    table = dict(baseline)
    for bits in product(range(2), repeat=3):
        subset = mask_of([6]+[2*i+b for i, b in enumerate(bits)])
        table[subset] += Q((-1)**sum(bits), 4)
    assert table != baseline
    assert project(n, table) == project(n, baseline)
    try:
        reconstruct(n, m, table)
    except ValueError as error:
        assert "does not represent" in str(error)
    else:
        raise AssertionError("the kernel perturbation is outside the model")

    check_noisy_fit(n, m, table)


def check_noisy_fit(n, m, table):
    order, fit, kkt = fit_noisy(n, m, table)
    assert kkt <= 1e-9
    assert all(weight >= 0 for weight in fit.values())
    residual = {subset: value-table[subset] for subset, value in values_for_order(order, m, fit)}
    violation = 0.0
    for i, j, split in ordered_splits(order):
        if multiplier(n, m, j-i):
            g = sum(r for subset, r in residual.items() if crosses(subset, split))
            key = canonical(split, (1 << n)-1)
            violation = max(violation, abs(g) if fit.get(key, 0) > 0 else -g)
    assert abs(violation-kkt) < 1e-8
    return order, fit


def check_active_noisy_fit():
    n, m = 4, 2
    table = {subset: Q(9 if subset == 5 else 0)
             for subset in map(mask_of, combinations(range(n), m))}
    order, fit = check_noisy_fit(n, m, table)
    seed = undo_projection(m, order, project(n, table))
    assert any(w < 0 for w in seed.values())
    clipped = {split: max(0, weight) for split, weight in seed.items()}
    fit_loss = sum((value-table[R])**2 for R, value in values_for_order(order, m, fit))
    clipped_loss = sum((value-table[R])**2 for R, value in values_for_order(order, m, clipped))
    assert fit_loss < clipped_loss


def check_error_sharpness():
    count = 0
    for n in range(4, 10):
        full = (1 << n)-1
        order = list(range(n))
        for m in range(2, n):
            eps = Q(1, 40)
            baseline = direct_table(n, m, {1 << i: Q(1) for i in range(n)})
            for i, j, split in ordered_splits(order):
                size = j-i
                factor = multiplier(n, m, size)
                if size in (1, n-1) or not factor:
                    continue
                a, aa, b, bb = i, (i+1) % n, j, (j+1) % n
                perturbed = {}
                for subset, value in baseline.items():
                    taxa = set(members(subset))
                    perturbed[subset] = value+eps*((a in taxa)-(aa in taxa))*((b in taxa)-(bb in taxa))
                projected = project(n, perturbed)
                key = canonical(split, full)
                error = undo_projection(m, order, projected).get(key, 0)
                assert error == 2*binomial(n-4, m-2)*eps/factor
                count += 1
    return count


if __name__ == "__main__":
    print(f"Rational circular models reconstructed: {check_circular_tables()}")
    print(f"Invisible-split ambiguity instances: {check_invisible_ambiguity()}")
    check_projection_kernel()
    check_active_noisy_fit()
    print("Projection-kernel rejection and two independent noisy KKT checks passed")
    print(f"Sharp visible weight perturbation instances: {check_error_sharpness()}")
