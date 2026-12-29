module

public import TriangleCoordinates.NetworkDefs

@[expose] public section
namespace TriangleCoordinates

noncomputable section

/-- `owner i t` locates the cut edge at port `t` of cycle `i`.
A two-ended cut connects distinct cycles. -/
def incidence {I E : Type} (w : Wiring I E) (owner : I → Port → E) : Prop :=
  (∀ i t, w.first (owner i t) = (i,t) ∨ w.second (owner i t) = some (i,t)) ∧
  (∀ e, owner (w.first e).1 (w.first e).2 = e) ∧
  ∀ e t, w.second e = some t → owner t.1 t.2 = e ∧ t.1 ≠ (w.first e).1

/-- The local factorization of Proposition 12 for each selected cycle, on
the polynomial extension of the CF map. Each input edge occurs at its
full probability, including shared cuts. -/
def singleSite {I E Z : Type} (owner : I → Port → E) (cf : Config I E → Z) : Prop :=
  ∀ (i : I) (p q : Config I E), (∀ j, j ≠ i → p.cycle j = q.cycle j) →
    (∀ e, (∀ t, owner i t ≠ e) → p.edge e = q.edge e) →
    ports (observe (attach (p.cycle i) (fun t => p.edge (owner i t)))) =
    ports (observe (attach (q.cycle i) (fun t => q.edge (owner i t)))) →
    cf p = cf q

def multiply (p : Parameters) (v : Port → ℝ) : Parameters :=
  attach (core p) (fun t => leg p t * v t)

def edgeScale (o : Coordinates) (v : Port → ℝ) : Coordinates :=
  ⟨o.a*v .A*v .B,o.b*v .A,o.c*v .B,o.d*v .C,o.e*v .A*v .C,o.f*v .B*v .C⟩

end

end TriangleCoordinates
