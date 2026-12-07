"""Exact event-code reconstruction on a given Willson-normal network."""


def hierarchy(parent_state):
    """Encode each state by the edge labels on its rooted hierarchy path."""
    roots = {state for state, parent in parent_state.items() if parent is None}
    if len(roots) != 1:
        raise ValueError("a hierarchy must have one root")
    result = {}
    for state in parent_state:
        path = set()
        vertex = state
        while parent_state[vertex] is not None:
            if vertex in path:
                raise ValueError("the hierarchy has a cycle")
            path.add(vertex)
            vertex = parent_state[vertex]
            if vertex not in parent_state:
                raise ValueError("a hierarchy parent is absent")
        result[state] = frozenset(path)
    return result


def normal_structure(parents, base):
    """Check a topologically ordered rooted network and find normal witnesses."""
    count = len(parents)
    if not count or parents[0]:
        raise ValueError("vertex zero must be the root")
    children = [[] for _ in parents]
    ancestors = [set() for _ in parents]
    for v, incoming in enumerate(parents):
        if v and (
            not incoming
            or len(set(incoming)) != len(incoming)
            or any(not 0 <= p < v for p in incoming)
        ):
            raise ValueError("parents must precede their child")
        for p in incoming:
            if any(p in ancestors[q] for q in incoming):
                raise ValueError("the network contains a redundant arc")
            children[p].append(v)
            ancestors[v].add(p)
            ancestors[v].update(ancestors[p])
    if not set(base) <= set(range(count)):
        raise ValueError("a base label is missing from the network")
    if 0 not in base or any(v not in base for v, kids in enumerate(children) if len(kids) <= 1):
        raise ValueError("the base set must contain the root, leaves and unary vertices")
    witness = {}
    for v in reversed(range(count)):
        if v in base:
            witness[v] = v
        else:
            witness[v] = next(
                (witness[c] for c in children[v] if len(parents[c]) == 1),
                None,
            )
            if witness[v] is None:
                raise ValueError("a vertex has no normal path to the base set")
    return children, witness


def validate_event_history(parents, carriers):
    """Recover origins and check SH1–SH5 at every vertex."""
    if carriers[0]:
        raise ValueError("root may not carry derived events")
    origins = []
    seen = set()
    for v, incoming in enumerate(parents):
        inherited = set().union(*(carriers[p] for p in incoming))
        new = carriers[v] - inherited
        if seen.intersection(new):
            raise ValueError("an event has multiple origins")
        if len(incoming) == 1 and not inherited <= carriers[v]:
            raise ValueError("a normal child loses a parental event")
        if len(incoming) > 1 and any(not origins[p] <= carriers[v] for p in incoming):
            raise ValueError("a hybrid loses an event originating at a parent")
        origins.append(frozenset(new))
        seen.update(new)
    return tuple(origins)


def reconstruct_events(parents, sampled_carriers):
    """Apply Willson's known-network recurrences, followed by SH checks."""
    children, witness = normal_structure(parents, sampled_carriers)
    carriers = []
    for v, incoming in enumerate(parents):
        if v in sampled_carriers:
            carriers.append(frozenset(sampled_carriers[v]))
            continue
        ordinary = [c for c in children[v] if len(parents[c]) == 1]
        a = sampled_carriers[witness[ordinary[0]]]
        if len(ordinary) >= 2:
            b = sampled_carriers[witness[ordinary[1]]]
            carriers.append(frozenset(a & b))
            continue
        other = next(c for c in children[v] if c != ordinary[0])
        b = sampled_carriers[witness[other]]
        permitted = set().union(*(carriers[p] for p in incoming))
        inherited = permitted if len(incoming) == 1 else a & permitted
        carriers.append(frozenset(inherited | (a & b)))
    origins = validate_event_history(parents, carriers)
    return tuple(carriers), origins


def reconstruct_genomes(parents, observed, alphabets):
    """Encode, reconstruct, and decode all states, or raise on incompatibility."""
    for states in observed.values():
        if len(states) != len(alphabets):
            raise ValueError("a genome's character count is incorrect")
    inverse = [{frozenset(code): state for state, code in alphabet.items()} for alphabet in alphabets]
    if any(len(alphabet) != len(lookup) for alphabet, lookup in zip(alphabets, inverse, strict=True)):
        raise ValueError("every alphabet code must be injective")
    try:
        encoded = {
            v: frozenset(
                (j, event)
                for j, state in enumerate(states)
                for event in alphabets[j][state]
            )
            for v, states in observed.items()
        }
    except KeyError as exc:
        raise ValueError("a sampled state is outside the alphabet") from exc

    carriers, origins = reconstruct_events(parents, encoded)
    genomes = []
    for registry in carriers:
        events = [set() for _ in alphabets]
        for j, event in registry:
            events[j].add(event)
        try:
            states = [lookup[frozenset(code)] for lookup, code in zip(inverse, events, strict=True)]
        except KeyError as exc:
            raise ValueError("reconstructed events do not encode a state") from exc
        genomes.append(tuple(states))
    return tuple(genomes), origins
