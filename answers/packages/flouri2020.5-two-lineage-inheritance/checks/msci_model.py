"""Layered population histories and inheritance laws for the MSci calculator."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Any


def rational(x: Any) -> Q:
    """Read JSON decimals as rational numbers."""
    if isinstance(x, bool) or not isinstance(x, (Q, int, str)):
        raise TypeError("Use integers or quoted decimal or rational numbers")
    return Q(x)


def positive(x: Any) -> Q:
    value = rational(x)
    if value <= 0:
        raise ValueError("Expected a strictly positive number")
    return value


def label(x: Any) -> str:
    if not isinstance(x, str) or not x:
        raise ValueError("Expected a nonempty name")
    return x


def fields(obj: Any, required: str, optional: str = "") -> None:
    """Catch misspelled parameters before applying any defaults."""
    if not isinstance(obj, dict):
        raise TypeError("Expected an object")
    need, may = set(required.split()), set(optional.split())
    if not need <= set(obj) <= need | may:
        raise ValueError(
            f"Missing {sorted(need - set(obj))}, unexpected {sorted(set(obj) - need - may)}"
        )


@dataclass(frozen=True)
class Law:
    """A point mass or beta law for a single locus and pulse."""

    fixed: Q | None = None
    beta: tuple[Q, Q] | None = None

    @staticmethod
    def parse(data: Any) -> Law:
        if isinstance(data, dict):
            fields(data, "beta")
            if not isinstance(data["beta"], list) or len(data["beta"]) != 2:
                raise ValueError("A beta law needs two positive shapes")
            a, b = data["beta"]
            return Law(beta=(positive(a), positive(b)))
        p = rational(data)
        if not 0 <= p <= 1:
            raise ValueError("Fixed inheritance probabilities must lie in [0,1]")
        return Law(fixed=p)

    def mixed(self, left: int, right: int) -> Q:
        if min(left, right) < 0:
            raise ValueError("Routing counts must be nonnegative")
        if self.fixed is not None:
            return self.fixed**left * (1 - self.fixed) ** right
        assert self.beta is not None
        a, b = self.beta
        value = Q(1)
        for j in range(left):
            value *= (a + j) / (a + b + j)
        for j in range(right):
            value *= (b + j) / (a + b + left + j)
        return value


Counts = tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class Mixture:
    """One categorical draw shared by all pulses within a locus."""

    components: tuple[tuple[Q, tuple[Law, ...]], ...]

    @staticmethod
    def parse(data: Any, pulses: tuple[str, ...]) -> Mixture:
        if not isinstance(data, list) or not data:
            raise ValueError("Each stratum needs a nonempty list of components")
        components = []
        for item in data:
            fields(item, "weight pulses")
            if not isinstance(item["pulses"], dict) or set(item["pulses"]) != set(
                pulses
            ):
                raise ValueError("Each component must specify every pulse exactly once")
            laws = tuple(Law.parse(item["pulses"][h]) for h in pulses)
            components.append((positive(item["weight"]), laws))
        if sum(w for w, _ in components) != 1:
            raise ValueError("Component probabilities must sum to one exactly")
        return Mixture(tuple(components))

    def mixed(self, counts: Counts, pulse: int | None = None, degree: int = 0) -> Q:
        """Compute the joint routing moment, optionally times a power of one P."""
        total = Q(0)
        for weight, laws in self.components:
            term = weight
            for h, ((left, right), law) in enumerate(zip(counts, laws, strict=True)):
                term *= law.mixed(left + (degree if h == pulse else 0), right)
            total += term
        return total


@dataclass(frozen=True)
class Route:
    left: str
    right: str | None = None
    pulse: int | None = None


@dataclass(frozen=True)
class Epoch:
    duration: Q
    rates: dict[str, Q]
    parents: dict[str, Route]


@dataclass(frozen=True)
class Network:
    """Younger to older time intervals with simultaneous upper boundary events."""

    epochs: tuple[Epoch, ...]
    pulses: tuple[str, ...]
    root: str
    root_rate: Q

    @staticmethod
    def parse(data: Any) -> Network:
        fields(data, "epochs root root_theta")
        root = label(data["root"])
        root_rate = 2 / positive(data["root_theta"])
        if not isinstance(data["epochs"], list):
            raise TypeError("Epochs must be a list in order of increasing age")
        epochs = []
        pulses: list[str] = []
        for item in data["epochs"]:
            fields(item, "duration theta parents")
            duration = rational(item["duration"])
            if duration < 0:
                raise ValueError("Epoch duration cannot be negative")
            if not isinstance(item["theta"], dict) or not item["theta"]:
                raise ValueError("Each epoch needs population sizes")
            rates = {label(p): 2 / positive(t) for p, t in item["theta"].items()}
            if not isinstance(item["parents"], dict) or set(rates) != set(
                item["parents"]
            ):
                raise ValueError("Each current population needs a parent rule")
            parents = {}
            for pop, rule in item["parents"].items():
                if isinstance(rule, str):
                    parents[pop] = Route(label(rule))
                else:
                    fields(rule, "id left right")
                    pulse = label(rule["id"])
                    if pulse in pulses:
                        raise ValueError(f"Duplicate pulse {pulse}")
                    left, right = label(rule["left"]), label(rule["right"])
                    if left == right:
                        raise ValueError("A pulse needs distinct parents")
                    parents[pop] = Route(left, right, len(pulses))
                    pulses.append(pulse)
            epochs.append(Epoch(duration, rates, parents))
        for i, epoch in enumerate(epochs):
            targets = set(epochs[i + 1].rates) if i + 1 < len(epochs) else {root}
            for route in epoch.parents.values():
                if route.left not in targets or (
                    route.right is not None and route.right not in targets
                ):
                    raise ValueError("Each parent must exist in the next older epoch")
        return Network(tuple(epochs), tuple(pulses), root, root_rate)


@dataclass(frozen=True)
class Locus:
    name: str
    stratum: str
    populations: tuple[str, ...]
    dna: tuple[str, ...]
    mutation: Q

    @staticmethod
    def parse(item: Any, network: Network) -> Locus:
        fields(item, "name stratum populations dna", "mutation")
        if not isinstance(item["populations"], list) or not isinstance(
            item["dna"], list
        ):
            raise TypeError("Populations and sequences must be lists")
        pops = tuple(label(p) for p in item["populations"])
        dna = tuple(label(row).upper() for row in item["dna"])
        entry = set(network.epochs[0].rates) if network.epochs else {network.root}
        if not dna or len(dna) != len(pops) or not set(pops) <= entry:
            raise ValueError("Each sequence must come from a sampled population")
        if len({len(row) for row in dna}) != 1 or not all(
            set(row) <= set("ACGT") for row in dna
        ):
            raise ValueError(
                "Use complete aligned ACGT sequences of equal positive length"
            )
        return Locus(
            label(item["name"]),
            label(item["stratum"]),
            pops,
            dna,
            positive(item.get("mutation", 1)),
        )


@dataclass(frozen=True)
class Model:
    """A genome-wide candidate for the distribution of locus-specific effects."""

    name: str
    prior: Q
    strata: dict[str, Mixture]


def parse(data: Any) -> tuple[Network, list[Locus], list[Model]]:
    fields(data, "network loci models")
    network = Network.parse(data["network"])
    if not isinstance(data["loci"], list) or not isinstance(data["models"], list):
        raise TypeError("Loci and models must be lists")
    loci = [Locus.parse(item, network) for item in data["loci"]]
    if not loci or len({locus.name for locus in loci}) != len(loci):
        raise ValueError("Loci need distinct names")
    models = []
    for item in data["models"]:
        fields(item, "name prior strata")
        if not isinstance(item["strata"], dict) or not {
            locus.stratum for locus in loci
        } <= set(item["strata"]):
            raise ValueError("Each model must cover every sampled stratum")
        strata = {
            label(key): Mixture.parse(value, network.pulses)
            for key, value in item["strata"].items()
        }
        models.append(Model(label(item["name"]), positive(item["prior"]), strata))
    if not models or len({m.name for m in models}) != len(models):
        raise ValueError("Models need distinct names")
    if sum(m.prior for m in models) != 1:
        raise ValueError("Model probabilities must sum to one exactly")
    return network, loci, models
