"""Construct the binary network and its two-state character from a hypergraph."""
from dataclasses import dataclass, field


@dataclass
class Network:
    parents: list = field(default_factory=list)
    children: list = field(default_factory=list)
    states: dict = field(default_factory=dict)
    ports: list = field(default_factory=list)

    def node(self, state=None):
        number = len(self.parents)
        self.parents.append([])
        self.children.append([])
        if state is not None:
            self.states[number] = state
        return number

    def arc(self, parent, child):
        self.parents[child].append(parent)
        self.children[parent].append(child)


def build(vertex_count, edges, stack_free=False):
    """Each leaf's node number is its unique taxon label."""
    if vertex_count < 2:
        raise ValueError("the scaffold requires at least two vertices")
    network = Network()
    gates = [network.node() for _ in range(vertex_count)]
    network.ports = [[] for _ in gates]
    for gate in gates:
        network.arc(gate, network.node(0))
    bottoms = gates.copy()
    scaffold = gates.copy()

    for edge in edges:
        if len(edge) < 2 or len(set(edge)) != len(edge):
            raise ValueError("each edge must contain at least two distinct vertices")
        for _ in range(2):
            endpoints = []
            for vertex in edge:
                if vertex < 0 or vertex >= vertex_count:
                    raise ValueError("invalid endpoint")
                port = network.node()
                network.arc(bottoms[vertex], port)
                bottoms[vertex] = port
                network.ports[vertex].append(port)
                endpoints.append(port)
            source = endpoints[0]
            for level, other in enumerate(endpoints[1:]):
                if stack_free and level:
                    intermediate = network.node()
                    network.arc(source, intermediate)
                    auxiliary = network.node()
                    scaffold.append(auxiliary)
                    side = network.node()
                    network.arc(intermediate, side)
                    network.arc(auxiliary, side)
                    network.arc(auxiliary, network.node(0))
                    network.arc(side, network.node(0))
                    source = intermediate
                reticulation = network.node()
                network.arc(source, reticulation)
                network.arc(other, reticulation)
                source = reticulation
            network.arc(source, network.node(1))

    for bottom in bottoms:
        network.arc(bottom, network.node(0))
    while len(scaffold) > 1:
        root = network.node()
        network.arc(root, scaffold.pop())
        network.arc(root, scaffold.pop())
        scaffold.append(root)
    return network
