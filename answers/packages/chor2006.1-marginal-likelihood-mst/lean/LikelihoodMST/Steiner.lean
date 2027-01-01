module

public import LikelihoodMST.Defs

@[expose] public noncomputable section

namespace LikelihoodMST

theorem graph_transfer {I E G V : Type} [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [DecidableEq G] (t : Tree I E) (L : Finset I → ℝ)
    (w : E → ℝ) (ha : Allocated t L w) (q : ℕ) (ξ β : ℝ) (hξ : 0 ≤ ξ) (hβ : 0 ≤ β)
    (hres : Restricted t q ξ)
    (endpts : G → V × V) (label : I → V) (price : G → ℝ) (hprice : ∀ g, 0 ≤ price g)
    (hblocks : ∀ s : Finset I, 2 ≤ s.card → s.card ≤ q →
      ∃ D : Finset G, Links endpts label D s ∧
        (∑ g ∈ D, price g) ≤ (1 + ξ) * L s + ξ / Fintype.card I)
    (out : Finset G) (hgraph : ∀ D : Finset G, Links endpts label D Finset.univ →
      (∑ g ∈ out, price g) ≤ β * ∑ g ∈ D, price g) :
    (∑ g ∈ out, price g) ≤ β * ((1 + ξ)^2 * L Finset.univ + ξ) := by
  sorry

theorem decode_parts {G B J : Type} [DecidableEq G] [Fintype B] [Fintype J]
    (price : G → ℝ) (out : Finset G) (part : B → Finset G)
    (split : out = Finset.univ.biUnion part)
    (hd : ∀ b c, b ≠ c → Disjoint (part b) (part c))
    (P : B → J → ℝ) (hpos : ∀ b j, 0 < P b j)
    (hpaid : ∀ b, (∑ j, -Real.log (P b j)) ≤ ∑ g ∈ part b, price g) :
    (∑ j, -Real.log (∏ b, P b j)) ≤ ∑ g ∈ out, price g := by
  sorry

theorem budget_feasible {I E : Type} [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] (t : Tree I E) (L b : Finset I → ℝ)
    (w : E → ℝ) (ha : Allocated t L w) (δ : ℝ) (hδ : 0 < δ)
    (hspan : ∀ s : Finset I, 2 ≤ s.card → (spanEdges s t).Nonempty)
    (hb : ∀ s : Finset I, 2 ≤ s.card → b s ≤ L s + δ) :
    ∃ y : E → ℝ, (∀ e, δ ≤ y e) ∧
      (∀ s : Finset I, 2 ≤ s.card → b s ≤ ∑ e ∈ spanEdges s t, y e) ∧
      (∑ e, y e) = L Finset.univ + Fintype.card E * δ := by
  sorry

end LikelihoodMST
