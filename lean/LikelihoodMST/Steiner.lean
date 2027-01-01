module

public import LikelihoodMST.Defs

@[expose] public noncomputable section

namespace LikelihoodMST

/-- Connecting a cover by a union of graph edge sets. Paper `lem:graph`. -/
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
  obtain ⟨B, hcover, hcard, hsize, hcost⟩ := hres w ha.1
  choose! D hlink hbound using hblocks
  have hconnected : Links endpts label (B.biUnion D) Finset.univ := by
    rintro f ⟨i, -, j, -, hi, hj⟩
    obtain ⟨s, hs, a, ha', b, hb', hab⟩ := hcover (f ∘ label) ⟨i, j, hi, hj⟩
    obtain ⟨g, hg, hcross⟩ := hlink s (hsize s hs).1 (hsize s hs).2 f
      ⟨a, ha', b, hb', hab⟩
    exact ⟨g, Finset.mem_biUnion.mpr ⟨s, hs, hg⟩, hcross⟩
  have hunion : (∑ g ∈ B.biUnion D, price g) ≤ ∑ s ∈ B, ∑ g ∈ D s, price g := by
    rw [← Finset.sup_eq_biUnion]
    refine Finset.apply_sup_le_sum (f := fun T : Finset G ↦ ∑ g ∈ T, price g)
      (by simp) ?_ B
    intro S T
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun g _ ↦ hprice g)
  have htotal : (∑ s ∈ B, L s) ≤ (1 + ξ) * L Finset.univ := by
    rw [ha.2.1] at hcost
    exact (Finset.sum_le_sum fun s _ ↦ ha.2.2 s).trans hcost
  have herror : (B.card : ℝ) * (ξ / Fintype.card I) ≤ ξ := by
    by_cases hI : Fintype.card I = 0
    · simpa [hI] using hξ
    calc
      _ ≤ (Fintype.card I : ℝ) * (ξ / Fintype.card I) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = ξ := mul_div_cancel₀ ξ (by exact_mod_cast hI)
  refine (hgraph _ hconnected).trans (mul_le_mul_of_nonneg_left (hunion.trans ?_) hβ)
  calc
    _ ≤ ∑ s ∈ B, ((1 + ξ) * L s + ξ / Fintype.card I) :=
      Finset.sum_le_sum fun s hs ↦ hbound s (hsize s hs).1 (hsize s hs).2
    _ ≤ (1 + ξ)^2 * L Finset.univ + ξ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        sq, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left htotal (by positivity)) herror

/-- Additivity and cost bound for disjoint purchased parts. Paper `lem:decode`. -/
theorem decode_parts {G B J : Type} [DecidableEq G] [Fintype B] [Fintype J]
    (price : G → ℝ) (out : Finset G) (part : B → Finset G)
    (split : out = Finset.univ.biUnion part)
    (hd : ∀ b c, b ≠ c → Disjoint (part b) (part c))
    (P : B → J → ℝ) (hpos : ∀ b j, 0 < P b j)
    (hpaid : ∀ b, (∑ j, -Real.log (P b j)) ≤ ∑ g ∈ part b, price g) :
    (∑ j, -Real.log (∏ b, P b j)) ≤ ∑ g ∈ out, price g := by
  calc
    _ = ∑ j, ∑ b, -Real.log (P b j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.log_prod (fun b _ ↦ (hpos b j).ne'), Finset.sum_neg_distrib]
    _ = ∑ b, ∑ j, -Real.log (P b j) := Finset.sum_comm
    _ ≤ ∑ b, ∑ g ∈ part b, price g := Finset.sum_le_sum fun b _ ↦ hpaid b
    _ = ∑ g ∈ out, price g := by
      rw [split, Finset.sum_biUnion (fun b _ c _ hbc ↦ hd b c hbc)]

/-- Real feasibility of the price program. Paper `lem:prices`. -/
theorem budget_feasible {I E : Type} [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] (t : Tree I E) (L b : Finset I → ℝ)
    (w : E → ℝ) (ha : Allocated t L w) (δ : ℝ) (hδ : 0 < δ)
    (hspan : ∀ s : Finset I, 2 ≤ s.card → (spanEdges s t).Nonempty)
    (hb : ∀ s : Finset I, 2 ≤ s.card → b s ≤ L s + δ) :
    ∃ y : E → ℝ, (∀ e, δ ≤ y e) ∧
      (∀ s : Finset I, 2 ≤ s.card → b s ≤ ∑ e ∈ spanEdges s t, y e) ∧
      (∑ e, y e) = L Finset.univ + Fintype.card E * δ := by
  refine ⟨fun e ↦ w e + δ, fun e ↦ le_add_of_nonneg_left (ha.1 e), ?_, ?_⟩
  · intro s hs
    obtain ⟨e, he⟩ := hspan s hs
    rw [Finset.sum_add_distrib]
    exact (hb s hs).trans (add_le_add (ha.2.2 s)
      (Finset.single_le_sum (f := fun _ ↦ δ) (fun _ _ ↦ hδ.le) he))
  · rw [Finset.sum_add_distrib, ha.2.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end LikelihoodMST
