import QuasiShadows.Model

namespace QuasiShadows

theorem restrict_assign_free_bit {n : ℕ} (V : Mask n → Cost) (A B : Mask n)
    (i : Fin n) (_freeOne : i ∉ A) (_freeZero : i ∉ B) :
    restrictionMin V A B =
      min (restrictionMin V (insert i A) B) (restrictionMin V A (insert i B)) := by
  classical
  unfold restrictionMin
  rw [← Finset.inf_union]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.insert_subset_iff, Finset.disjoint_insert_right]
  tauto

theorem extend_downward_min {n : ℕ} (J : Mask n → Mask n → Cost) (A B : Mask n) :
    downwardMin J A B = min (J A B)
      (min (A.inf (fun i => downwardMin J (A.erase i) B))
           (B.inf (fun j => downwardMin J A (B.erase j)))) := by
  classical
  unfold downwardMin
  apply le_antisymm
  · have mem : (A, B) ∈ A.powerset ×ˢ B.powerset :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr le_rfl, Finset.mem_powerset.mpr le_rfl⟩
    refine le_min (Finset.inf_le (f := fun AB => J AB.1 AB.2) mem)
      (le_min (Finset.le_inf ?_) (Finset.le_inf ?_))
    · intro i _
      apply Finset.le_inf
      intro ⟨C, D⟩ h
      rcases Finset.mem_product.mp h with ⟨hC, hD⟩
      exact Finset.inf_le (Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hC).trans (Finset.erase_subset _ _)), hD⟩)
    · intro j _
      apply Finset.le_inf
      intro ⟨C, D⟩ h
      rcases Finset.mem_product.mp h with ⟨hC, hD⟩
      exact Finset.inf_le (Finset.mem_product.mpr
        ⟨hC, Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hD).trans (Finset.erase_subset _ _))⟩)
  · apply Finset.le_inf
    intro ⟨C, D⟩ h
    rcases Finset.mem_product.mp h with ⟨hC, hD⟩
    by_cases eC : C = A
    · subst C
      by_cases eD : D = B
      · subst D
        exact min_le_left _ _
      · have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hD, eD⟩
        obtain ⟨j, hj, hjD⟩ := Finset.ssubset_iff_exists_subset_erase.mp hlt
        exact (min_le_right _ _).trans ((min_le_right _ _).trans
          ((Finset.inf_le hj).trans (Finset.inf_le
            (Finset.mem_product.mpr ⟨hC, Finset.mem_powerset.mpr hjD⟩))))
    · have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hC, eC⟩
      obtain ⟨i, hi, hiC⟩ := Finset.ssubset_iff_exists_subset_erase.mp hlt
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        ((Finset.inf_le hi).trans (Finset.inf_le
          (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hiC, hD⟩))))

private theorem credit_mono {n : ℕ} (g : Fin n → Fin n → ℕ)
    {A B C D : Mask n} (hAC : A ⊆ C) (hBD : B ⊆ D) :
    credit g A B ≤ credit g C D := by
  unfold credit
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ D, (g i j : ℤ) := by
      exact Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hBD (fun j _ _ => Int.natCast_nonneg _))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hAC
      (fun i _ _ => Finset.sum_nonneg (fun j _ => Int.natCast_nonneg _))

theorem exact_layer_transform {n : ℕ} (g : Fin n → Fin n → ℕ)
    (V : Mask n → Cost) (q : Mask n) :
    transformed g V q = Finset.univ.inf (fun p => minusCredit (V p) (agreementCredit g p q)) := by
  classical
  apply le_antisymm
  · apply Finset.le_inf
    intro p _
    have hmem : (p ∩ q, complement p ∩ complement q) ∈ q.powerset ×ˢ (complement q).powerset :=
      Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    refine (Finset.inf_le hmem).trans ?_
    unfold minusCredit agreementCredit
    apply add_le_add_left
    apply Finset.inf_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_left, ?_⟩
    exact Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).1).2 hi)
  · apply Finset.le_inf
    intro ⟨A, B⟩ hab
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have ha := Finset.mem_powerset.mp ha
    have hb := Finset.mem_powerset.mp hb
    let completions : Finset (Mask n) := Finset.univ.filter fun p => A ⊆ p ∧ Disjoint p B
    have ne : completions.Nonempty := ⟨q, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ha, Finset.disjoint_left.mpr (fun i hi hj =>
        (Finset.mem_sdiff.mp (hb hj)).2 hi)⟩⟩
    obtain ⟨p, hp, hV⟩ := Finset.exists_mem_eq_inf' ne V
    rw [Finset.inf'_eq_inf] at hV
    have hm : restrictionMin V A B = V p := hV
    simp only [hm]
    obtain ⟨_, hap, hpb⟩ := Finset.mem_filter.mp hp
    have hmA : A ⊆ p ∩ q := fun i hi => Finset.mem_inter.mpr ⟨hap hi, ha hi⟩
    have hmB : B ⊆ complement p ∩ complement q := fun i hi =>
      Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp hpb h hi⟩, hb hi⟩
    refine (Finset.inf_le (Finset.mem_univ p)).trans ?_
    unfold minusCredit agreementCredit
    exact add_le_add_right (WithTop.coe_le_coe.mpr (neg_le_neg (credit_mono g hmA hmB))) _

theorem conditioned_join {Prefix Suffix : Type}
    (prefixes : Finset Prefix) (suffixes : Finset Suffix)
    (left : Prefix → Cost) (right : Suffix → Cost) :
    (prefixes ×ˢ suffixes).inf (fun ix => left ix.1 + right ix.2) =
      prefixes.inf left + suffixes.inf right := by
  classical
  by_cases hP : prefixes.Nonempty
  · by_cases hS : suffixes.Nonempty
    · obtain ⟨p, hp, hleft⟩ := Finset.exists_mem_eq_inf' hP left
      obtain ⟨s, hs, hright⟩ := Finset.exists_mem_eq_inf' hS right
      rw [Finset.inf'_eq_inf] at hleft hright
      apply le_antisymm
      · rw [hleft, hright]
        have hmem : (p, s) ∈ prefixes ×ˢ suffixes := Finset.mem_product.mpr ⟨hp, hs⟩
        exact Finset.inf_le (f := fun ix : Prefix × Suffix => left ix.1 + right ix.2) hmem
      · apply Finset.le_inf
        intro ix hx
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
        exact add_le_add (Finset.inf_le hx₁) (Finset.inf_le hx₂)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hP]

private theorem advance_reset {n : ℕ} (x : Coordinate n) (p : Mask n) :
    advance (x, p) ∅ = (x, ∅) := by
  simp [advance]

private theorem edgeCost_reset {n : ℕ} (I : Instance n) (s : State n) :
    edgeCost I s ∅ = 0 := by
  simp [edgeCost, freshCost, agreementCredit, credit]

private theorem incoming_cost_le_empty {n : ℕ} (I : Instance n) (x : Coordinate n)
    (p : Mask n) (P : Path n) :
    pathCost I (x, p) P ≤ pathCost I (x, ∅) P := by
  cases P with
  | nil => simp [pathCost]
  | cons q qs =>
    simp only [pathCost, advance, edgeCost]
    have nonneg : 0 ≤ agreementCredit I.opening p q :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _))
    have noCredit : agreementCredit I.opening ∅ q = 0 := by simp [agreementCredit, credit]
    rw [noCredit, sub_zero]
    gcongr
    exact sub_le_self _ nonneg

private theorem reset_erasure_cost {n : ℕ} (I : Instance n) (s : State n) (P : Path n) :
    pathCost I s (P.filter (fun q => decide (q ≠ ∅))) ≤ pathCost I s P := by
  induction P generalizing s with
  | nil => simp [pathCost]
  | cons q qs ih =>
    by_cases hq : q = ∅
    · subst q
      rcases s with ⟨x, p⟩
      simp only [List.filter_cons, ne_self_iff_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, pathCost, edgeCost_reset, zero_add, advance_reset]
      exact (incoming_cost_le_empty I x p _).trans (ih (x, ∅))
    · have keep : decide (q ≠ ∅) = true := by simpa using hq
      simp only [List.filter_cons, keep, ↓reduceIte, pathCost]
      exact add_le_add_right (ih (advance s q)) _

theorem pathCost_append {n : ℕ} (I : Instance n) (s : State n) (P Q : Path n) :
    pathCost I s (P ++ Q) = pathCost I s P + pathCost I (endpoint s P) Q := by
  induction P generalizing s with
  | nil => simp [pathCost, endpoint]
  | cons q qs ih => simp [pathCost, endpoint, ih, add_assoc]

private theorem erase_legal {n : ℕ} (I : Instance n) (x : Coordinate n) (p p' : Mask n)
    (P : Path n) (h : legalFrom I true (x, p) P) :
    legalFrom I false (x, p') (P.filter (fun q => decide (q ≠ ∅))) := by
  induction P generalizing x p p' with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨step, tail⟩ := h
    by_cases eq : q = ∅
    · subst q
      simpa [advance_reset] using ih x ∅ p' (by simpa [advance_reset] using tail)
    · have keep : decide (q ≠ ∅) = true := decide_eq_true eq
      simp only [List.filter_cons, keep, ↓reduceIte, legalFrom]
      refine ⟨⟨Or.inl (Finset.nonempty_iff_ne_empty.mpr eq), step.2⟩, ?_⟩
      exact ih _ q q tail

private theorem erase_endpoint {n : ℕ} (x : Coordinate n) (p p' : Mask n) (P : Path n) :
    (endpoint (x, p') (P.filter (fun q => decide (q ≠ ∅)))).1 = (endpoint (x, p) P).1 := by
  induction P generalizing x p p' with
  | nil => rfl
  | cons q qs ih =>
    by_cases eq : q = ∅
    · subst q
      simpa [endpoint, advance_reset] using ih x ∅ p'
    · have keep : decide (q ≠ ∅) = true := decide_eq_true eq
      simp only [List.filter_cons, keep, ↓reduceIte, endpoint, List.foldl_cons, advance]
      exact ih (fun i => x i + if i ∈ q then 1 else 0) q q

private theorem erase_vertices {n : ℕ} (x : Coordinate n) (p p' : Mask n) (P : Path n)
    (v : State n) (hv : v ∈ vertices (x, p') (P.filter (fun q => decide (q ≠ ∅)))) :
    v = (x, p') ∨ v ∈ vertices (x, p) P := by
  induction P generalizing x p p' with
  | nil => simp [vertices] at hv; exact Or.inl hv
  | cons q qs ih =>
    by_cases eq : q = ∅
    · subst q
      have hv' : v ∈ vertices (x, p') (qs.filter (fun q => decide (q ≠ ∅))) := by simpa using hv
      rcases ih x ∅ p' hv' with hv₀ | hv₁
      · exact Or.inl hv₀
      · exact Or.inr (by simp [vertices, advance_reset, hv₁])
    · have keep : decide (q ≠ ∅) = true := decide_eq_true eq
      simp only [List.filter_cons, keep, ↓reduceIte, vertices, List.mem_cons] at hv ⊢
      rcases hv with hv₀ | hv₁
      · exact Or.inl hv₀
      · rcases ih (fun i => x i + if i ∈ q then 1 else 0) q q hv₁ with hv₂ | hv₂
        · refine Or.inr (Or.inr ?_)
          rw [hv₂]
          cases qs <;> simp [advance, vertices]
        · exact Or.inr (Or.inr hv₂)

theorem reset_erasure {n : ℕ} (I : Instance n) (A : Set (State n)) (P : Path n)
    (valid : complete I true start P) (allowed : inside A start P) :
    let Q := P.filter (fun q => decide (q ≠ ∅))
    complete I false start Q ∧ inside A start Q ∧ pathCost I start Q ≤ pathCost I start P := by
  have first : start ∈ vertices start P := by cases P <;> simp [vertices]
  refine ⟨⟨erase_legal I _ _ _ P valid.1, (erase_endpoint _ _ _ P).trans valid.2⟩,
    ?_, reset_erasure_cost I start P⟩
  intro v hv
  rcases erase_vertices _ _ _ P v hv with e | h
  · exact e ▸ allowed start first
  · exact allowed v h

end QuasiShadows
