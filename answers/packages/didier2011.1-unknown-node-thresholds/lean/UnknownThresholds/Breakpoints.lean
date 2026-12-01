import UnknownThresholds.Core

namespace UnknownThresholds

theorem affineOff_affine (a b : ℝ) : AffineOff (fun x => a + b * x) ∅ := by
  intro l r hlr hK
  exact ⟨a, b, fun x hx hy => rfl⟩

theorem affineOff_mono {f : ℝ → ℝ} {K L : Finset ℝ}
    (h : AffineOff f K) (hKL : K ⊆ L) : AffineOff f L := by
  intro l r hlr hL
  exact h l r hlr (fun z hz => hL z (hKL hz))

theorem affineOff_add {f g : ℝ → ℝ} {K L : Finset ℝ}
    (hf : AffineOff f K) (hg : AffineOff g L) :
    AffineOff (fun x => f x + g x) (K ∪ L) := by
  intro l r hlr hKL
  obtain ⟨a,b,hf'⟩ := hf l r hlr (fun z hz => hKL z (Finset.mem_union_left L hz))
  obtain ⟨c,d,hg'⟩ := hg l r hlr (fun z hz => hKL z (Finset.mem_union_right K hz))
  refine ⟨a+c,b+d,?_⟩
  intro x hx hy
  change f x + g x = _
  rw [hf' x hx hy, hg' x hx hy]
  ring

theorem affineOff_affine_add {f : ℝ → ℝ} {K : Finset ℝ}
    (hf : AffineOff f K) (a b : ℝ) :
    AffineOff (fun x => a + b*x + f x) K := by
  simpa using affineOff_add (affineOff_affine a b) hf

theorem affineOff_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (K : ι → Finset ℝ) (h : ∀ i ∈ s, AffineOff (f i) (K i)) :
    AffineOff (fun x => ∑ i ∈ s, f i x) (s.biUnion K) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simpa using affineOff_affine 0 0
  | @insert i s hi ih =>
    intro h
    have h0 := h i (Finset.mem_insert_self i s)
    have h1 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using affineOff_add h0 h1

/-- A monotone continuous function can cross a horizontal level at one selected point;
    a flat level interval needs no additional knots for the cap operation. -/
theorem cap_certificate (f : ℝ → ℝ) (hf : Monotone f) (hc : Continuous f)
    (c : ℝ) (K : Finset ℝ) (hK : AffineOff f K) :
    ∃ L : Finset ℝ, AffineOff (fun x => min c (f x)) L ∧ L.card ≤ K.card + 1 := by
  classical
  by_cases hex : ∃ z : ℝ, f z = c
  · obtain ⟨z,hz⟩ := hex
    refine ⟨insert z K, ?_, Finset.card_insert_le _ _⟩
    intro l r hlr hL
    have hout : ¬ (l < z ∧ z < r) := hL z (Finset.mem_insert_self _ _)
    by_cases hr : r ≤ z
    · obtain ⟨a,b,hab⟩ := hK l r hlr
        (fun w hw => hL w (Finset.mem_insert_of_mem hw))
      refine ⟨a,b,?_⟩
      intro x hx hy
      have hfx : f x ≤ c := by simpa [hz] using hf (hy.trans hr)
      change min c (f x) = _
      rw [min_eq_right hfx, hab x hx hy]
    · have hzl : z ≤ l := by
        by_contra h
        exact hout ⟨lt_of_not_ge h, lt_of_not_ge hr⟩
      refine ⟨c,0,?_⟩
      intro x hx hy
      have hfx : c ≤ f x := by simpa [hz] using hf (hzl.trans hx)
      simp [min_eq_left hfx]
  · by_cases h0 : f 0 ≤ c
    · have hall : ∀ x : ℝ, f x ≤ c := by
        intro x
        by_contra h
        exact hex (intermediate_value_univ₂ hc continuous_const h0 (le_of_not_ge h))
      refine ⟨K, ?_, Nat.le_succ _⟩
      have heq : (fun x : ℝ => min c (f x)) = f :=
        funext (fun x => min_eq_right (hall x))
      rw [heq]
      exact hK
    · have hall : ∀ x : ℝ, c ≤ f x := by
        intro x
        by_contra h
        exact hex (intermediate_value_univ₂ hc continuous_const
          (le_of_not_ge h) (le_of_not_ge h0))
      refine ⟨K, ?_, Nat.le_succ _⟩
      have hconst : AffineOff (fun _ : ℝ => c) K :=
        affineOff_mono (by simpa using affineOff_affine c 0) (Finset.empty_subset K)
      have heq : (fun x : ℝ => min c (f x)) = (fun _ => c) :=
        funext (fun x => min_eq_left (hall x))
      rw [heq]
      exact hconst

theorem floor_certificate (f : ℝ → ℝ) (hf : Monotone f) (hc : Continuous f)
    (c : ℝ) (K : Finset ℝ) (hK : AffineOff f K) :
    ∃ L : Finset ℝ, AffineOff (fun x => max c (f x)) L ∧ L.card ≤ K.card + 1 := by
  classical
  by_cases hex : ∃ z : ℝ, f z = c
  · obtain ⟨z,hz⟩ := hex
    refine ⟨insert z K, ?_, Finset.card_insert_le _ _⟩
    intro l r hlr hL
    have hout : ¬ (l < z ∧ z < r) := hL z (Finset.mem_insert_self _ _)
    by_cases hr : r ≤ z
    · refine ⟨c,0,?_⟩
      intro x hx hy
      have hfx : f x ≤ c := by simpa [hz] using hf (hy.trans hr)
      simp [max_eq_left hfx]
    · have hzl : z ≤ l := by
        by_contra h
        exact hout ⟨lt_of_not_ge h, lt_of_not_ge hr⟩
      obtain ⟨a,b,hab⟩ := hK l r hlr
        (fun w hw => hL w (Finset.mem_insert_of_mem hw))
      refine ⟨a,b,?_⟩
      intro x hx hy
      have hfx : c ≤ f x := by simpa [hz] using hf (hzl.trans hx)
      change max c (f x) = _
      rw [max_eq_right hfx, hab x hx hy]
  · by_cases h0 : f 0 ≤ c
    · have hall : ∀ x : ℝ, f x ≤ c := by
        intro x
        by_contra h
        exact hex (intermediate_value_univ₂ hc continuous_const h0 (le_of_not_ge h))
      refine ⟨K, ?_, Nat.le_succ _⟩
      have hconst : AffineOff (fun _ : ℝ => c) K :=
        affineOff_mono (by simpa using affineOff_affine c 0) (Finset.empty_subset K)
      have heq : (fun x : ℝ => max c (f x)) = (fun _ => c) :=
        funext (fun x => max_eq_left (hall x))
      rw [heq]
      exact hconst
    · have hall : ∀ x : ℝ, c ≤ f x := by
        intro x
        by_contra h
        exact hex (intermediate_value_univ₂ hc continuous_const
          (le_of_not_ge h) (le_of_not_ge h0))
      refine ⟨K, ?_, Nat.le_succ _⟩
      have heq : (fun x : ℝ => max c (f x)) = f :=
        funext (fun x => max_eq_right (hall x))
      rw [heq]
      exact hK

theorem clamp_certificate (f : ℝ → ℝ) (hf : Monotone f) (hc : Continuous f)
    (K : Finset ℝ) (hK : AffineOff f K) :
    ∃ L : Finset ℝ, AffineOff (fun x => clamp (f x)) L ∧ L.card ≤ K.card + 2 := by
  obtain ⟨L,hL,hcardL⟩ := cap_certificate f hf hc 1 K hK
  have hmono : Monotone (fun x => min 1 (f x)) :=
    fun x y hxy => min_le_min le_rfl (hf hxy)
  obtain ⟨M,hM,hcardM⟩ := floor_certificate _ hmono (continuous_const.min hc) (-1) L hL
  exact ⟨M,hM,by omega⟩

theorem clipped_message_knots (t : CoreTree) (ht : Nonnegative t) :
    ∃ K : Finset ℝ, AffineOff (fun θ => clamp (message t θ)) K ∧ K.card ≤ 2 * count t := by
  classical
  induction t with
  | node a b n children ih =>
    rcases ht with ⟨hb,hchildren⟩
    choose K hK hcard using (fun i => ih i (hchildren i))
    let U := Finset.univ.biUnion K
    have hU : AffineOff
        (message (CoreTree.node a b n children)) U := by
      exact affineOff_affine_add
        (affineOff_sum Finset.univ _ K (fun i hi => hK i)) a b
    have hcardU : U.card ≤ 2 * ∑ i : Fin n, count (children i) := by
      calc
        U.card ≤ ∑ i : Fin n, (K i).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin n, 2 * count (children i) :=
          Finset.sum_le_sum (fun i hi => hcard i)
        _ = 2 * ∑ i : Fin n, count (children i) := (Finset.mul_sum _ _ _).symm
    obtain ⟨L,hL,hcardL⟩ := clamp_certificate _
      (message_monotone (.node a b n children) ⟨hb,hchildren⟩)
      (message_continuous _) U hU
    refine ⟨L,hL,?_⟩
    simp only [count]
    omega

theorem marginal_message_knots (a b : ℝ) (n : ℕ) (children : Fin n → CoreTree)
    (hchildren : ∀ i, Nonnegative (children i)) :
    ∃ K : Finset ℝ, AffineOff (message (CoreTree.node a b n children)) K ∧
      K.card ≤ 2 * ∑ i : Fin n, count (children i) := by
  classical
  choose K hK hcard using (fun i => clipped_message_knots (children i) (hchildren i))
  refine ⟨Finset.univ.biUnion K, ?_, ?_⟩
  · exact affineOff_affine_add
      (affineOff_sum Finset.univ _ K (fun i hi => hK i)) a b
  · calc
      (Finset.univ.biUnion K).card ≤ ∑ i : Fin n, (K i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin n, 2 * count (children i) :=
        Finset.sum_le_sum (fun i hi => hcard i)
      _ = 2 * ∑ i : Fin n, count (children i) := (Finset.mul_sum _ _ _).symm

theorem component_work_bound (m e : ℕ) (he : e ≤ m) :
    componentWork m e ≤ 26 * m * m + 8 * m := by
  have hprod : e * m ≤ m * m := Nat.mul_le_mul_right m he
  unfold componentWork
  nlinarith

end UnknownThresholds
