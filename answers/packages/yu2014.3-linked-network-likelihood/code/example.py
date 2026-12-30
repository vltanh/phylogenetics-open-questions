"""Synthetic topology comparison for a pair of sequences."""
from dataclasses import replace
from fractions import Fraction as Q

from linked import Alignment, Engine, Model
from search import Region, discrete_fit, grid_fit


def candidate(r, g, *, tree=None):
    """Equal terminal times. A crossover can split the left sample before parental choice."""
    t, d = Q(1, 5), Q(1, 2)
    pulse = (3, 4) if tree is None else (tree,)
    return Model(((2,), (3,), pulse, (5,), (5,)), (0, 1),
                 ((t,), (t,), (0,) * len(pulse), (d,), (d,)),
                 (1, 1, g, 1, 1), (r,), Q(1, 2))


def hypotheses(r):
    return {"left": candidate(r, 1, tree=3),
            "right": candidate(r, 0, tree=4),
            "pulse": candidate(r, Q(1, 2))}


def neighborhood(net):
    """Vary each positive duration, both rates and any interior inheritance probability."""
    h = Q(1, 10 ** 10)

    def shift(a):
        return replace(net, time=tuple(tuple(t + a if t else t for t in row) for row in net.time),
                       refresh=net.refresh + a, gaps=tuple(r + a for r in net.gaps),
                       gamma=tuple(g + a if 0 < g < 1 else g for g in net.gamma))

    return Region(net, shift(h))


def experiment():
    data = Alignment.from_rows(("AA", "AC"))
    for r in [0, 4]:
        models = hypotheses(r)
        best, trials = discrete_fit(models, data, 65)
        print(f"gap {r}, best {best.name}")
        for label, e in trials.items():
            print(f"  {label:<6} {float(e.value):.14f} ± {float(e.radius):.3g}")
        assert best.name == ("pulse" if r else "right")
        assert all(best.trial.lower > e.upper for name, e in trials.items() if name != best.name)
        for g, name in [(0, "right"), (1, "left")]:
            assert Engine(candidate(r, g), data).evaluate(65) == trials[name]
        if not r:
            assert 2 * trials["pulse"].value == trials["left"].value + trials["right"].value

    boxes = {name: neighborhood(net) for name, net in hypotheses(4).items()}
    best = grid_fit(boxes, data, 65, 1400, 0)
    assert best.name == "pulse"
    print(f"box optimum deficit at most {float(best.deficit):.8g}")
    assert best.deficit < Q(1, 10 ** 6)
    for label, region in boxes.items():
        sample = Engine(region.low, data).evaluate(65, 1400)
        width = region.width(len(data), 65, 1400)
        print(f"  {label:<6} {float(sample.value):.14f} ± {float(width):.3g}")
        if label != "pulse":
            assert sample.value + width < best.trial.lower


if __name__ == "__main__":
    experiment()
