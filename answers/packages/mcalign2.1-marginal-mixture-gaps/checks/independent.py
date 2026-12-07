"""Enumerate the expanded hidden-state machine on synthetic observed pairs."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product

from mixture import GapLaw, Model, align


def state_paths(x, y, model):
    """Sum and maximize paths by explicit state transitions and End choices."""
    laws = {"X": model.law_x, "Y": model.law_y}
    openings = {"X": model.open_x, "Y": model.open_y}
    survive = 1 - model.hazard
    by_display = defaultdict(list)

    def visit(i, j, display, state, joint):
        if i == len(x) and j == len(y):
            by_display[display].append(joint * model.hazard)
            return

        def emit(kind, target, transition):
            if not transition:
                return
            if kind == "M" and i < len(x) and j < len(y):
                emission = model.matches[x[i], y[j]]
                if emission:
                    visit(i + 1, j + 1, display + "M", target, joint * survive * transition * emission)
            if kind == "X" and i < len(x):
                visit(i + 1, j, display + "X", target, joint * survive * transition)
            if kind == "Y" and j < len(y):
                visit(i, j + 1, display + "Y", target, joint * survive * transition)

        if state is None:
            emit("M", None, 1 - model.open_x - model.open_y)
            for kind, law in laws.items():
                g = openings[kind]
                if law.head:
                    emit(kind, (kind, "head", 0), g)
                else:
                    for j_component, (mass, _) in enumerate(law.tail):
                        emit(kind, (kind, "tail", j_component), g * mass)
            return

        kind, phase, index = state
        law = laws[kind]
        if phase == "tail":
            _, stay = law.tail[index]
            emit("M", None, 1 - stay)
            emit(kind, state, stay)
            return

        remaining = 1 - sum(law.head[:index])
        emit("M", None, law.head[index] / remaining)
        if index + 1 < len(law.head):
            emit(kind, (kind, "head", index + 1), 1 - law.head[index] / remaining)
        else:
            for j_component, (mass, _) in enumerate(law.tail):
                emit(kind, (kind, "tail", j_component), mass / remaining)

    visit(0, 0, "", None, F(1))
    return by_display


def main():
    short = GapLaw((F(0), F(1)), ())
    zero_weight = GapLaw((), ((F(1), F(0)), (F(0), F(8, 9))))
    mixed = GapLaw((F(1, 9), F(2, 9)), ((F(1, 6), F(0)), (F(1, 2), F(4, 5))))
    matches = {(a, b): F(5, 4) if a == b else F(0) for a, b in product("AC", repeat=2)}
    for first, second in product((short, zero_weight, mixed), repeat=2):
        for open_x, open_y, hazard in (
            (F(0), F(0), F(3, 7)), (F(1, 3), F(2, 3), F(5, 6)), (F(1, 5), F(2, 7), F(1, 8))
        ):
            model = Model(matches, open_x, open_y, hazard, first, second)
            for x, y in product(("", "A", "AC", "AAC", "CACC"), repeat=2):
                literal = state_paths(x, y, model)
                weights = {path: sum(scores) for path, scores in literal.items()}
                score, trace = align(x, y, model)
                assert score == max(weights.values(), default=0)
                assert align(x, y, model, forward=True) == sum(weights.values())
                if score:
                    assert weights[trace] == score
                else:
                    assert trace == ""

    source = GapLaw((), ((F(1, 2), F(1, 10)), (F(1, 2), F(4, 5))))
    odds = {(a, b): F(3, 2) if a == b else F(1, 2) for a, b in product("AC", repeat=2)}
    model = Model(odds, F(1, 5), F(1, 5), F(1, 10), source, source)
    paths = state_paths("AACC", "AAA", model)
    assert max(paths, key=lambda path: sum(paths[path])) == "MMMX"
    assert max(paths, key=lambda path: max(paths[path])) == "MMXM"
    assert sum(paths["MMMX"]) == F(1594323, 500000000)
    assert sum(paths["MMXM"]) == F(5845851, 2000000000)
    print("Literal hidden-state transitions reproduce terminal weights, displayed MAP, and the strict decoder split.")


if __name__ == "__main__":
    main()
