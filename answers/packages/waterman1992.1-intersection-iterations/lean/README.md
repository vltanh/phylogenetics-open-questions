# Parametric alignment intersection searches

Use `lake build` and `lake env lean scripts/Audit.lean` at the Lake project root. The [comparator](palomar/ParametricIntersections/comparator.json) checks the public targets in the Solution against the Challenge. Only the statement templates in the Challenge use placeholders.

[Local alignment paths and search definitions](ParametricIntersections/Defs.lean) · [Contraction](ParametricIntersections/Newton.lean) · [Endpoint tests](ParametricIntersections/Endpoints.lean) · [Spacing](ParametricIntersections/Spacing.lean) · [Block traces](ParametricIntersections/Blocks.lean) · [Cost bounds](ParametricIntersections/Loss.lean) · [Trial identities](ParametricIntersections/Halving.lean) · [Inward tie rule](ParametricIntersections/Main.lean)

The manuscript maps the formal bounds to the traversal and explains the construction of the example words and the planar incidence argument. In the standalone archive the paper and exact checks are under `docs/` and `checks/` respectively.
