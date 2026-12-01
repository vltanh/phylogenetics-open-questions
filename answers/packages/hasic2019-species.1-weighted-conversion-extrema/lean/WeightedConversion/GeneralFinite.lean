import WeightedConversion.GeneralBound

namespace WeightedConversion
namespace General

variable {α : Type*} [DecidableEq α]

/-- The bounded witness class has finitely many real cost values, regardless
of rationality or signs of the three fixed weights. -/
theorem bounded_costs_finite (S G : Tree α) (d l c : ℝ) :
    (BoundedCosts S G d l c).Finite := by
  classical
  let U := ((Finset.range (2*G.size+1)).product
    (Finset.range (S.size*(2*G.size+1)+1))).product (Finset.range (2*G.size+1))
  let price : (ℕ × ℕ) × ℕ → ℝ := fun x =>
    d*(x.1.1-x.2 : ℕ)+l*(x.1.2-x.2 : ℕ)+c*x.2
  apply (U.image price).finite_toSet.subset
  rintro v ⟨R,hp,hbound,P,rfl⟩
  have hD : R.D ≤ 2*G.size := by omega
  have hleaf := Cone.leaf_budget R
  have hmon := Nat.mul_le_mul_left S.size (Nat.add_le_add_right hD 1)
  have hL : R.L ≤ S.size*(2*G.size+1) := by omega
  have hC : P.C ≤ 2*G.size := le_trans (pairing_card_bounds P).1 hD
  change P.cost d l c ∈ U.image price
  apply Finset.mem_image.mpr
  refine ⟨((R.D,R.L),P.C),?_,rfl⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hD),
     Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hL)⟩,
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hC)⟩

/-- Weighted reconciliation has an attained finite optimum for every valid
input and every nonnegative weight triple, including the discounted region. -/
theorem optimal_exists (S G : Tree α) (hS : S.unique) (hG : G.labels ⊆ S.labels)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Cone.OptionIso Q.project (some G) ∧ Q.D ≤ 2*(G.size-1) ∧
      IsLeast (Cone.GeneralCosts S G d l c) (J.cost d l c) := by
  rcases Cone.observed_history S G hG with ⟨R,hR⟩
  have hLive : R.project ≠ none := by simp [hR]
  rcases bounded_history R (Pairing.none R) hLive d l c hd hl hc with
    ⟨T,I,hT,hcost,hD⟩
  have htG : Cone.OptionIso T.project (some G) := by
    simpa only [hT,hR] using Cone.optionIso_refl (some G)
  have htD : T.D ≤ 2*(G.size-1) := by
    simpa only [hR,Cone.observedSize] using hD
  have hnonempty : (BoundedCosts S G d l c).Nonempty :=
    ⟨I.cost d l c,T,htG,htD,I,rfl⟩
  obtain ⟨v,hv,hmin⟩ := Set.exists_min_image (BoundedCosts S G d l c) id
    (bounded_costs_finite S G d l c) hnonempty
  rcases hv with ⟨Q,hQ,hQD,J,rfl⟩
  refine ⟨Q,J,hQ,hQD,⟨?_,?_⟩⟩
  · exact ⟨Q,hQ,J,rfl⟩
  · rintro w ⟨U,hu,P,rfl⟩
    have hULive : U.project ≠ none := by
      intro he
      simpa [he,Cone.OptionIso] using hu
    have hsize : Cone.observedSize U.project = G.size := by
      simpa only [Cone.observedSize] using Cone.optionIso_size hu
    rcases bounded_history U P hULive d l c hd hl hc with ⟨V,K,hVU,hcost,hVD⟩
    have hVG : Cone.OptionIso V.project (some G) := by simpa only [hVU] using hu
    have hbound : V.D ≤ 2*(G.size-1) := by simpa only [hsize] using hVD
    have hm := hmin (K.cost d l c) ⟨V,hVG,hbound,K,rfl⟩
    exact le_trans hm hcost

end General
end WeightedConversion
