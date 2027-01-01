module

public import LikelihoodMST.Spanning
public import LikelihoodMST.Grid
public import LikelihoodMST.Steiner

@[expose] public noncomputable section

namespace LikelihoodMST

theorem marginal_transfer {I E A J G V B F : Type} [Fintype I] [Fintype E] [Fintype A]
    [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq E] [DecidableEq A] [DecidableEq G]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u))
    (q : ℕ) (ξ β ε : ℝ) (hξ : 0 ≤ ξ) (hx : ξ ≤ 1) (hβ : 1 ≤ β) (he : 5*β*ξ ≤ ε)
    (hres : Restricted (.join (.here i) u) q ξ)
    (hgap : 1/2 ≤ loss K X Finset.univ (.join (.here i) u))
    (endpts : G → V × V) (label : I → V) (price : G → ℝ) (hprice : ∀ g, 0 ≤ price g)
    (hblocks : ∀ s : Finset I, 2 ≤ s.card → s.card ≤ q →
      ∃ D : Finset G, Links endpts label D s ∧
        (∑ g ∈ D, price g) ≤ (1+ξ) * loss K X s (.join (.here i) u) + ξ / Fintype.card I)
    (out : Finset G) (hlinks : Links endpts label out Finset.univ)
    (hgraph : ∀ D : Finset G, Links endpts label D Finset.univ →
      (∑ g ∈ out, price g) ≤ β * ∑ g ∈ D, price g)
    (part : B → Finset G) (split : out = Finset.univ.biUnion part)
    (hd : ∀ b c, b ≠ c → Disjoint (part b) (part c))
    (P : B → J → ℝ) (hpos : ∀ b j, 0 < P b j)
    (hpaid : ∀ b, (∑ j, -Real.log (P b j)) ≤ ∑ g ∈ part b, price g)
    (t' : Tree I F) (K' : F → A → A → ℝ)
    (hobs : observations t' = (Finset.univ : Finset I).val) (hbal : Balanced K')
    (hdecode : ∀ j, mass K' (X j) Finset.univ t' = ∏ b, P b j)
    (root : ℝ) (hroot : 0 ≤ root) :
    Links endpts label out Finset.univ ∧
    (∀ j, 0 < mass K' (X j) Finset.univ t') ∧
    loss K' X Finset.univ t' + root ≤
      (β + ε) * (loss K X Finset.univ (.join (.here i) u) + root) := by
  sorry

end LikelihoodMST
