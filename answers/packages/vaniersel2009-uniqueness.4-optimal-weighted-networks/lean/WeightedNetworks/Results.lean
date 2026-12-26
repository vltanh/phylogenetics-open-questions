module
public import WeightedNetworks.Defs
public section

namespace WeightedNetworks

private theorem sum_over_blocks (X Z : Taxa) (D : Fin 3 → Taxa) (f : Nat → Int)
    (hd : blocks X D) (hZ : Z ⊆ X) :
    (∑ a ∈ Z, f a) = ∑ i : Fin 3, ∑ a ∈ Z ∩ D i, f a := by
  classical
  symm
  simp_rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨i, hi, hUnique⟩ := hd.2 a (hZ ha)
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    exact ite_eq_right fun h => hj (hUnique j h)
  · simp

theorem rect_partition (X A B C : Taxa) (D : Fin 3 → Taxa) (w : Weight)
    (hd : blocks X D) (ha : A ⊆ X) (hb : B ⊆ X) (hc : C ⊆ X) :
    box w A B C = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      box w (A ∩ D i) (B ∩ D j) (C ∩ D k) := by
  let f (a b c : Nat) : Int :=
    if a < b ∧ a ≠ c ∧ b ≠ c then w (({a,b,c} : Taxa),c) else 0
  change (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c) =
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ a ∈ A ∩ D i, ∑ b ∈ B ∩ D j,
      ∑ c ∈ C ∩ D k, f a b c
  rw [sum_over_blocks X A D _ hd ha]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [sum_over_blocks X B D (fun b => ∑ c ∈ C, f _ b c) hd hb]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [sum_over_blocks X C D (fun c => f _ _ c) hd hc]
  simp_rw [Finset.sum_comm (s := B ∩ D j) (t := Finset.univ)]
  rw [Finset.sum_comm]

private theorem mem_triplets_of_wellFormed {X : Taxa} {P : Profile} (h : WellFormed X P) :
    P ⊆ triplets X := by
  classical
  rintro ⟨S, o⟩ ht
  obtain ⟨hSub, hCard, hOut⟩ := h (S,o) ht
  exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hSub,hCard⟩,
    Finset.mem_image.mpr ⟨o,hOut,rfl⟩⟩

private noncomputable def sumAbs (X : Taxa) (w : Weight) : ℤ :=
  ∑ t ∈ triplets X, |w t|

private theorem score_bounds (X : Taxa) (w : Weight) (N : Network) :
    -sumAbs X w ≤ score X w N ∧ score X w N ≤ sumAbs X w := by
  classical
  unfold score sumAbs
  rw [← Finset.sum_neg_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro t _
    split
    · exact neg_abs_le _
    · exact neg_nonpos.mpr (abs_nonneg _)
  · apply Finset.sum_le_sum
    intro t _
    split
    · exact le_abs_self _
    · exact abs_nonneg _

private noncomputable def hardCount (X : Taxa) (P Q : Profile) (N : Network) : ℤ := by
  classical
  exact ∑ t ∈ triplets X, if N.displays t then (if t ∈ P then 1 else 0) - (if t ∈ Q then 1 else 0)
    else 0

private theorem score_boosted (X : Taxa) (P Q : Profile) (w : Weight) (N : Network) :
    score X (boosted X P Q w) N = score X w N + bonus X w * hardCount X P Q N := by
  classical
  unfold score hardCount
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : N.displays t <;> by_cases hp : t ∈ P <;> by_cases hq : t ∈ Q <;>
    simp [boosted, h, hp, hq] <;> ring

private theorem hardCount_spec (X : Taxa) (P Q : Profile) (N : Network)
    (hp : WellFormed X P) (hq : WellFormed X Q) :
    hardCount X P Q N ≤ (P.card : ℤ) ∧
    (hardCount X P Q N = (P.card : ℤ) ↔ fits N P Q) := by
  classical
  let term : Triplet → ℤ := fun t =>
    if N.displays t then (if t ∈ P then 1 else 0) - (if t ∈ Q then 1 else 0) else 0
  let maxTerm : Triplet → ℤ := fun t => if t ∈ P then 1 else 0
  have maxSum : (∑ t ∈ triplets X, maxTerm t) = P.card := by
    simp only [maxTerm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hFilter : (triplets X).filter (fun x => x ∈ P) = P := by
      apply Finset.Subset.antisymm
      · intro t ht
        exact (Finset.mem_filter.mp ht).2
      · intro t ht
        exact Finset.mem_filter.mpr ⟨mem_triplets_of_wellFormed hp ht,ht⟩
    rw [hFilter]
  have hLe t : term t ≤ maxTerm t := by
    by_cases hd : N.displays t <;> by_cases hp : t ∈ P <;> by_cases hq : t ∈ Q <;>
      simp [term,maxTerm,hd,hp,hq]
  have hSame t : term t = maxTerm t ↔ (t ∈ P → N.displays t) ∧ (t ∈ Q → ¬ N.displays t) := by
    by_cases hd : N.displays t <;> by_cases hp : t ∈ P <;> by_cases hq : t ∈ Q <;>
      simp [term,maxTerm,hd,hp,hq]
  change (∑ t ∈ triplets X, term t) ≤ (P.card : ℤ) ∧
    (((∑ t ∈ triplets X, term t) = (P.card : ℤ)) ↔ fits N P Q)
  refine ⟨(Finset.sum_le_sum fun _ _ => hLe _).trans_eq maxSum, ?_⟩
  rw [← maxSum, Finset.sum_eq_sum_iff_of_le (fun t _ => hLe t)]
  constructor
  · intro hTerm
    exact ⟨fun t ht => ((hSame t).mp (hTerm t (mem_triplets_of_wellFormed hp ht))).1 ht,
      fun t ht => ((hSame t).mp (hTerm t (mem_triplets_of_wellFormed hq ht))).2 ht⟩
  · intro hFit t _
    exact (hSame t).mpr ⟨fun ht => hFit.1 t ht,fun ht => hFit.2 t ht⟩

theorem signed_constraints (X : Taxa) (P Q : Profile) (k : Nat) (w : Weight) (N : Network)
    (hp : WellFormed X P) (hq : WellFormed X Q)
    (hex : ∃ M, feasible X k M ∧ fits M P Q) (hopt : optimal X k (boosted X P Q w) N) :
    fits N P Q ∧ ∀ M, feasible X k M → fits M P Q → score X w M ≤ score X w N := by
  obtain ⟨M₀, hM₀, hFit₀⟩ := hex
  have hSpec := hardCount_spec X P Q N hp hq
  have hHard₀ := (hardCount_spec X P Q M₀ hp hq).2.mpr hFit₀
  have hN := hopt.2 M₀ hM₀
  rw [score_boosted,score_boosted,hHard₀] at hN
  have hBonus : bonus X w = 1 + 2 * sumAbs X w := rfl
  have hNonneg : 0 ≤ sumAbs X w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hFit : fits N P Q := by
    by_contra notFit
    have hlt : hardCount X P Q N + 1 ≤ (P.card : ℤ) := by
      have hne (he : hardCount X P Q N = (P.card : ℤ)) : False := notFit (hSpec.2.mp he)
      exact Int.add_one_le_iff.mpr (lt_of_le_of_ne hSpec.1 hne)
    have hGap := mul_le_mul_of_nonneg_left hlt (show 0 ≤ bonus X w by rw [hBonus]; omega)
    have hBound₀ := (score_bounds X w M₀).1
    have hBoundN := (score_bounds X w N).2
    rw [mul_add,mul_one,hBonus] at hGap
    rw [hBonus] at hN
    linarith
  refine ⟨hFit, fun M hM hFitM => ?_⟩
  have hOpt := hopt.2 M hM
  rw [score_boosted,score_boosted,(hardCount_spec X P Q M hp hq).2.mpr hFitM,
    hSpec.2.mpr hFit] at hOpt
  exact le_of_add_le_add_right hOpt

/-- Given an exact boosted optimizer, feasibility is detected by whether it satisfies the hard constraints. -/
theorem signed_constraints_feasible_iff (X : Taxa) (P Q : Profile) (k : Nat)
    (w : Weight) (N : Network) (hp : WellFormed X P) (hq : WellFormed X Q)
    (hopt : optimal X k (boosted X P Q w) N) :
    (∃ M, feasible X k M ∧ fits M P Q) ↔ fits N P Q := by
  exact ⟨fun h => (signed_constraints X P Q k w N hp hq h hopt).1,
    fun h => ⟨N, hopt.1, h⟩⟩

private theorem decoded_hard_count (X : Taxa) (P Q : Profile) (w : Weight) (N : Network) :
    (score X (boosted X P Q w) N + sumAbs X w) / bonus X w = hardCount X P Q N := by
  obtain ⟨hLo, hHi⟩ := score_bounds X w N
  have hNonneg : 0 ≤ sumAbs X w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : bonus X w = 1 + 2 * sumAbs X w := rfl
  have hBPos : 0 < bonus X w := by rw [hB]; omega
  have hSmall : (score X w N + sumAbs X w) / bonus X w = 0 := by
    apply Int.ediv_eq_zero_of_lt
    · omega
    · rw [hB]
      omega
  rw [score_boosted, add_right_comm, Int.add_mul_ediv_left _ _ hBPos.ne', hSmall, zero_add]

/-- The integer quotient of the boosted optimum detects feasibility of the hard observations. -/
theorem signed_constraints_decode (X : Taxa) (P Q : Profile) (k : Nat)
    (w : Weight) (N : Network) (hp : WellFormed X P) (hq : WellFormed X Q)
    (hopt : optimal X k (boosted X P Q w) N) :
    ((score X (boosted X P Q w) N + ∑ t ∈ triplets X, |w t|) / bonus X w = (P.card : ℤ)) ↔
      ∃ M, feasible X k M ∧ fits M P Q := by
  change ((score X (boosted X P Q w) N + sumAbs X w) / bonus X w = (P.card : ℤ)) ↔ _
  rw [decoded_hard_count, (hardCount_spec X P Q N hp hq).2]
  exact (signed_constraints_feasible_iff X P Q k w N hp hq hopt).symm

/-- A single positive denominator clears every rational weight in the fixed taxon set. -/
theorem rational_weight_encoding (X : Taxa) (w : Triplet → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ v : Weight, ∀ t ∈ triplets X, (v t : ℚ) = (d : ℚ) * w t := by
  let d := ∏ t ∈ triplets X, (w t).den
  have hd : 0 < d := Finset.prod_pos fun t _ => (w t).den_pos
  refine ⟨d, hd, fun t => (w t).num * ↑(d / (w t).den), ?_⟩
  intro t ht
  have hDiv : (w t).den ∣ d := Finset.dvd_prod_of_mem (fun q => (w q).den) ht
  have hScale : ((d / (w t).den : ℕ) : ℚ) * ((w t).den : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hDiv
  have hDen : ((w t).den : ℚ) ≠ 0 := by exact_mod_cast (w t).den_nz
  calc
    _ = ((w t).num : ℚ) * ((d / (w t).den : ℕ) : ℚ) := by push_cast; rfl
    _ = (d : ℚ) * (((w t).num : ℚ) / ((w t).den : ℚ)) := by
      rw [← hScale]
      field_simp
    _ = _ := by rw [Rat.num_div_den]

private theorem score_encoded (X : Taxa) (w : Triplet → ℚ)
    (d : ℕ) (v : Weight) (hCode : ∀ t ∈ triplets X, (v t : ℚ) = (d : ℚ) * w t)
    (N : Network) : (score X v N : ℚ) = (d : ℚ) * rationalScore X w N := by
  classical
  unfold score rationalScore
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : N.displays t
  · simp [h, hCode t ht]
  · simp [h]

/-- An exact penalized integer optimizer is rationally optimal on the feasible hard constraints. -/
theorem rational_signed_constraints (X : Taxa) (P Q : Profile) (k : Nat)
    (w : Triplet → ℚ) (d : ℕ) (hd : 0 < d) (v : Weight)
    (hCode : ∀ t ∈ triplets X, (v t : ℚ) = (d : ℚ) * w t) (N : Network)
    (hp : WellFormed X P) (hq : WellFormed X Q)
    (hex : ∃ M, feasible X k M ∧ fits M P Q)
    (hopt : optimal X k (boosted X P Q v) N) :
    fits N P Q ∧ ∀ M, feasible X k M → fits M P Q → rationalScore X w M ≤ rationalScore X w N := by
  obtain ⟨hFit, hOpt⟩ := signed_constraints X P Q k v N hp hq hex hopt
  refine ⟨hFit, fun M hM hFitM => ?_⟩
  have hCast : (score X v M : ℚ) ≤ (score X v N : ℚ) := by exact_mod_cast hOpt M hM hFitM
  rw [score_encoded X w d v hCode M, score_encoded X w d v hCode N] at hCast
  exact (mul_le_mul_iff_of_pos_left (by exact_mod_cast hd : (0 : ℚ) < d)).mp hCast

end WeightedNetworks
