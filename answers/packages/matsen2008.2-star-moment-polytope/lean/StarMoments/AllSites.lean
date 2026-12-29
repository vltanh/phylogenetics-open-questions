module

public import StarMoments.SiteMinimum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section
open scoped Classical BigOperators
namespace StarMoments

variable {n : ℕ}

private abbrev OddSlot (n : ℕ) :=
  ↥(Finset.univ.filter (fun A : Subsets n => ¬ Even A.card))

private theorem slot_odd (A : OddSlot n) : ¬ Even A.val.card :=
  (Finset.mem_filter.mp A.property).2

private theorem slot_count (hn : 0 < n) : Fintype.card (OddSlot n) = 2^(n-1) := by
  let i : Fin n := ⟨0,hn⟩
  let U := Finset.univ.erase i
  have hi : i ∉ U := Finset.notMem_erase _ _
  have hu : insert i U = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  let f (A : Subsets n) := if ¬ Even A.card then (1:ℕ) else 0
  have hs : (∑ A ∈ (insert i U).powerset, f A) = 2^(n-1) := by
    rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ U.powerset, 1 := by
        apply Finset.sum_congr rfl
        intro S hS
        have h : i ∉ S := fun hm => hi (Finset.mem_powerset.mp hS hm)
        unfold f
        simp only [Finset.card_insert_of_notMem h, Nat.even_iff]
        split <;> split <;> omega
      _ = 2^(n-1) := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset, U,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hu, Finset.powerset_univ] at hs
  unfold OddSlot
  rw [Fintype.card_coe]
  simpa only [f, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] using hs

private theorem positive_cone_dimension {I J : Type} [Fintype I] [Fintype J]
    (hi : 0 < Fintype.card I) (L : (I → ℝ) →ₗ[ℝ] (J → ℝ))
    (h : ∀ u, (∀ j, 0 ≤ L u j) → u = 0) : Fintype.card I < Fintype.card J := by
  have hin : Function.Injective L := by
    intro x y he
    apply sub_eq_zero.mp
    apply h
    rw [map_sub,he, sub_self]
    exact fun _ => le_rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hin
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hle
  apply lt_of_le_of_ne hle
  intro he
  have hdim : Module.finrank ℝ (I → ℝ) = Module.finrank ℝ (J → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, he]
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hin
  obtain ⟨u, hu⟩ := hsur (fun _ => 1)
  have hz := h u (by rw [hu]; exact fun _ => zero_le_one)
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (hi.trans_le hle)
  rw [hz, map_zero] at hu
  exact zero_ne_one (congrFun hu j : (0:ℝ) = 1)

private theorem small_positive {I : Type} [Fintype I] (a b : I → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, 0 < t → t ≤ d → ∀ i, 0 < a i + t*b i := by
  by_cases h : (Finset.univ : Finset I).Nonempty
  · let f (i) := a i / (1 + |b i|)
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f h
    refine ⟨f i, div_pos (ha i) (by positivity), ?_⟩
    intro t ht hti j
    have hh := (le_div_iff₀ (show 0 < 1 + |b j| by positivity)).mp
      (hti.trans (hi j (Finset.mem_univ j)))
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (b j)) ht.le]
  exact ⟨1,one_pos,fun _ _ _ i => (h ⟨i,Finset.mem_univ _⟩).elim⟩

private theorem weighted_endpoints {w : Profile n}
    (hw : ∀ S, 0 ≤ w S) (hn : (∑ S, w S) = 1) :
    closedCFN (fun z => ∑ S, w S * starTable (endpoint S) z) := by
  rw [closed_iff_star, star_weights]
  refine ⟨w,hw,hn,?_⟩
  funext A
  rw [mixture_fourier]
  simp only [endpoint_transform,endpointSum]

private theorem central_law {T : Type} [Fintype T] (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    ∃ t : Table n, closedCFN t ∧ (∀ z, 0 < t z) ∧
      ∀ j, j ∉ tightTests c b → b j < pair (c j) t := by
  let N : ℝ := Fintype.card (Subsets n)
  have hN : 0 < N := by unfold N; positivity
  let u : ℝ := 1/N
  have hu : 0 < u := div_pos one_pos hN
  have hs : (∑ _ : Subsets n, u) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * (1/N) = 1
    field_simp
  let v (S : Subsets n) := starTable (endpoint S)
  let t : Table n := fun z => ∑ S, u * v S z
  have ht : closedCFN t := weighted_endpoints (fun _ => hu.le) hs
  have hpos (z) : 0 < t z := by
    unfold t v
    rw [← Finset.mul_sum]
    exact mul_pos hu (site_total_positive z)
  have hh := (hdesc t hpos (closed_law ht).2).mp ht
  refine ⟨t,ht,hpos,?_⟩
  intro j hj
  apply (hh j).lt_of_ne
  intro he
  have hmin (S) : b j ≤ pair (c j) (v S) := by
    let w : Profile n := fun A => (u + unitRow S A)/2
    have hw (A) : 0 ≤ w A := by unfold w unitRow; split <;> positivity
    have hw' : (∑ A, w A) = 1 := by
      simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, hs]
      have hrow : (∑ A, unitRow S A) = 1 := by
        simpa only [pair,mul_one] using unit_pair S (fun _ => (1:ℝ))
      rw [hrow]
      norm_num
    let s (z) := (t z + v S z)/2
    have hs' : closedCFN s := by
      have eq : s = (fun z => ∑ A, w A * starTable (endpoint A) z) := by
        funext z
        simp only [s,t,v,w,div_mul_eq_mul_div,add_mul, ← Finset.sum_div,
          Finset.sum_add_distrib]
        simp [unitRow,ite_mul]
      rw [eq]
      exact weighted_endpoints hw hw'
    have hp (z) : 0 < s z :=
      div_pos (add_pos_of_pos_of_nonneg (hpos z) ((site_law (endpoint_parameter S)).1 z))
        (by norm_num)
    have hg := (hdesc s hp (closed_law hs').2).mp hs' j
    unfold s at hg
    rw [pair_mean] at hg
    linarith
  have hav : (∑ A, u * pair (c j) (v A)) = pair (c j) t := by
    simp only [pair,t,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro A _
    ring
  have eq : (∑ _ : Subsets n, u * b j) = ∑ A, u * pair (c j) (v A) := by
    rw [hav, ← Finset.sum_mul, hs, one_mul, he]
  have hall := (Finset.sum_eq_sum_iff_of_le
    (fun S (_ : S ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hmin S) hu.le)).mp eq
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun S =>
    (mul_left_cancel₀ hu.ne' (hall S (Finset.mem_univ _))).symm⟩)

private def oddShift (u : OddSlot n → ℝ) : Table n :=
  fun z => ∑ A, u A * character A.val z

private theorem shift_total (u : OddSlot n → ℝ) : ∑ z, oddShift u z = 0 := by
  unfold oddShift
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro A _
  have hn : A.val ≠ ∅ := by
    intro he
    apply slot_odd A
    simp [he]
  rw [← Finset.mul_sum, character_sum, ite_eq_right hn, mul_zero]

private theorem shift_fourier (u : OddSlot n → ℝ) (A : OddSlot n) :
    fourier (oddShift u) A.val = u A * (2:ℝ)^n := by
  simp only [fourier, oddShift, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, character_orthogonal]
  rw [Finset.sum_eq_single_of_mem A (Finset.mem_univ A)]
  · simp
  intro B _ h
  rw [ite_eq_right (show B.val ≠ A.val from fun e => h (Subtype.ext e)), mul_zero]

private theorem perturb_odd {T : Type} [Fintype T] (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p))
    (u : OddSlot n → ℝ) (hu : ∀ j ∈ tightTests c b, 0 ≤ pair (c j) (oddShift u)) :
    u = 0 := by
  obtain ⟨t,ht,hpos,hslack⟩ := central_law c b hdesc
  let J := Finset.univ \ tightTests c b
  obtain ⟨d,hd,hsite⟩ := small_positive t (oddShift u) hpos
  obtain ⟨r,hr,htest⟩ := small_positive
    (fun j : J => pair (c j) t - b j) (fun j : J => pair (c j) (oddShift u))
    (fun j => sub_pos.mpr (hslack j (Finset.mem_sdiff.mp j.property).2))
  let ε := min d r
  have hε : 0 < ε := lt_min hd hr
  let p : Table n := fun z => t z + ε * oddShift u z
  have hp : ∀ z, 0 < p z := hsite ε hε (min_le_left ..)
  have hs : (∑ z, p z) = 1 := by
    simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, shift_total,
      (closed_law ht).2, mul_zero, add_zero]
  have hc : closedCFN p := by
    apply (hdesc p hp hs).mpr
    intro j
    have he : pair (c j) p = pair (c j) t + ε * pair (c j) (oddShift u) := by
      simp only [pair, p, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    rw [he]
    by_cases h : j ∈ tightTests c b
    · have hh := (hdesc t hpos (closed_law ht).2).mp ht j
      exact hh.trans (le_add_of_nonneg_right (mul_nonneg hε.le (hu _ h)))
    have hh := htest ε hε (min_le_right ..) ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩
    change 0 < pair (c j) t - b j + ε * pair (c j) (oddShift u) at hh
    linarith
  funext A
  have h1 := ((closed_iff_halfspaces t).mp ht).1.2 A.val (slot_odd A)
  have h2 := ((closed_iff_halfspaces p).mp hc).1.2 A.val (slot_odd A)
  unfold p at h2
  rw [fourier_add, fourier_smul, h1, zero_add, shift_fourier] at h2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hε.ne')).resolve_right (by positivity)

/-- `thm:allsite` Any description on positive probability laws must include more tests tight at every endpoint than there are odd coordinates. -/
theorem tight_count {T : Type} [Fintype T] (hn : 3 ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2^(n-1) + 1 ≤ (tightTests c b).card := by
  let L : (OddSlot n → ℝ) →ₗ[ℝ] (↥(tightTests c b) → ℝ) := {
    toFun := fun u j => pair (c j) (oddShift u)
    map_add' := by
      intro u v
      funext j
      simp only [pair, oddShift, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a u
      funext j
      simp only [pair, oddShift, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_assoc, mul_left_comm, RingHom.id_apply]
  }
  have hn' : 0 < n := by omega
  have hc := positive_cone_dimension (I := OddSlot n) (by rw [slot_count hn']; positivity) L
    (fun u hu => perturb_odd c b hdesc u (fun j hj => hu ⟨j,hj⟩))
  rw [slot_count hn', Fintype.card_coe] at hc
  exact hc

/-- `thm:allsite` Tight tests and the necessary tests for positive symmetric laws give a lower bound on arbitrary positive laws. -/
theorem all_site_count {T : Type} [Fintype T] (hn : 3 ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    (fullRows n).card + 2 ≤ Fintype.card T := by
  have ht := tight_count hn c b hdesc
  have hp := positive_site_count hn c b (fun t hpos hq => hdesc t hpos
    (by simpa [fourier, character] using hq.1))
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (tightTests c b))
  rw [Finset.card_univ] at hc
  have hr := positive_rows_card hn
  have hh : 0 < (2:ℕ)^(n-1) := by positivity
  omega

private def oddNormal : Option (OddSlot n) → Table n
  | some A => character A.val
  | none => fun z => -(∑ A : OddSlot n, character A.val z)

private theorem odd_normalized (t : Table n) (hs : (∑ z, t z) = 1) :
    normalized (fourier t) ↔ ∀ i : Option (OddSlot n), 0 ≤ pair (oddNormal i) t := by
  have ea (A : OddSlot n) : pair (oddNormal (some A)) t = fourier t A.val := by
    simp [pair, oddNormal, fourier, mul_comm]
  have eb : pair (oddNormal none) t = -(∑ A : OddSlot n, fourier t A.val) := by
    simp only [pair, oddNormal, fourier, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp [mul_comm]
  constructor
  · intro h i
    cases i with
    | some A => rw [ea, h.2 _ (slot_odd A)]
    | none =>
      rw [eb, Finset.sum_eq_zero (fun A _ => h.2 _ (slot_odd A)), neg_zero]
  intro h
  refine ⟨by simpa [fourier, character] using hs, ?_⟩
  intro S hS
  let A : OddSlot n := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩⟩
  have ha (B : OddSlot n) : 0 ≤ fourier t B.val := (h (some B)).trans (ea B).le
  have hb := h none
  rw [eb, neg_nonneg] at hb
  exact le_antisymm ((Finset.single_le_sum (fun B _ => ha B)
    (Finset.mem_univ A)).trans hb) (ha A)

/-- `thm:allsite` The exact minimum over all positive laws exceeds the full facet count by two. -/
theorem all_site_minimum {T : Type} [Fintype T] (hn : 3 ≤ n) :
    (∃ c : T → Table n, ∃ b : T → ℝ,
      ∀ t : Table n, (∀ z, 0 < t z) → (∑ z, t z) = 1 →
        (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) ↔
      (fullRows n).card + 2 ≤ Fintype.card T := by
  constructor
  · rintro ⟨c,b,h⟩
    exact all_site_count hn c b h
  intro h
  let c : (↥(positiveRows n) ⊕ Option (OddSlot n)) → Table n :=
    Sum.elim (fun r => siteNormal r.val) oddNormal
  have hc : Fintype.card (↥(positiveRows n) ⊕ Option (OddSlot n)) ≤ Fintype.card T := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_option, slot_count (by omega : 0 < n)]
    have hr := positive_rows_card hn
    have hh : 0 < (2:ℕ)^(n-1) := by positivity
    omega
  obtain ⟨d,hd⟩ := pad_table_tests (J := T) c hc
  refine ⟨d, fun _ => 0, ?_⟩
  intro t ht hs
  rw [← hd t]
  constructor
  · intro hmem j
    have hq := ((closed_iff_halfspaces _).mp hmem).1
    cases j with
    | inl r => exact (positive_site_iff hn t ht hq).mp hmem r.val r.property
    | inr A => exact (odd_normalized t hs).mp hq A
  intro htests
  have hq := (odd_normalized t hs).mpr (fun A => htests (.inr A))
  exact (positive_site_iff hn t ht hq).mpr (fun r hr => htests (.inl ⟨r,hr⟩))

end StarMoments
