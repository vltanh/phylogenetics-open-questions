import MutationCollapse.Bounds

set_option autoImplicit false
open scoped BigOperators
open Finset

namespace MutationCollapse

lemma bestIndex_max {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → ℕ → ℝ) (a : ι → ℕ) (j : ι) :
    R j (a j) ≤ R (bestIndex R a) (a (bestIndex R a)) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun i => R i (a i)) Finset.univ_nonempty)).2 j (mem_univ j)

theorem certificate_step {ι : Type*} [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hanti : ∀ i, Antitone (R i))
    (a : ι → ℕ) (ha : SelectedDominates R a) (i : ι)
    (hmax : ∀ l, R l (a l) ≤ R i (a i)) :
    SelectedDominates R (Function.update a i (a i+1)) := by
  intro x j hj l
  have hhead : R l (Function.update a i (a i+1) l) ≤ R l (a l) := by
    by_cases hl : l = i
    · subst l
      simpa using hanti i (Nat.le_succ (a i))
    · simp [Function.update_of_ne hl]
  by_cases hx : x = i
  · subst x
    simp only [Function.update_same] at hj
    have hcase : j < a i ∨ j = a i := by omega
    rcases hcase with hj | rfl
    · exact hhead.trans (ha i j hj l)
    · exact hhead.trans (hmax l)
  · have hj' : j < a x := by simpa [Function.update_of_ne hx] using hj
    exact hhead.trans (ha x j hj' l)

theorem greedy_certificate {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hanti : ∀ i, Antitone (R i)) (n : ℕ) :
    SelectedDominates R (greedy R n) := by
  induction n with
  | zero => intro i j hj; simp [greedy] at hj
  | succ n ih =>
      exact certificate_step R hanti (greedy R n) ih
        (bestIndex R (greedy R n)) (bestIndex_max R (greedy R n))

theorem greedy_budget {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (n : ℕ) : (∑ i, greedy R n i) = n := by
  induction n with
  | zero => simp [greedy]
  | succ n ih =>
      let a := greedy R n
      let i := bestIndex R a
      change (∑ j, Function.update a i (a i+1) j) = n+1
      rw [sum_update_of_mem (mem_univ i)]
      have hh := sum_sdiff (s₁ := ({i} : Finset ι)) (s₂ := univ)
        (subset_univ _) (f := a)
      simp only [sum_singleton] at hh
      change (∑ j, a j) = n at ih
      omega

lemma cells_card {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    (cells a).card = ∑ i, a i := by
  simp [cells, card_sigma]

lemma cells_mem {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (x : Sigma fun _ : ι => ℕ) : x ∈ cells a ↔ x.2 < a x.1 := by
  simp [cells]

/-- Equal-size collections with every left factor at most every right factor. -/
lemma all_factors_product_le {α : Type*} [DecidableEq α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (A B : Finset α)
    (hc : A.card = B.card)
    (hdom : ∀ x ∈ A, ∀ y ∈ B, f x ≤ f y) :
    (∏ x ∈ A, f x) ≤ ∏ y ∈ B, f y := by
  revert hc hdom
  induction A using Finset.induction_on generalizing B with
  | empty =>
      intro hc hdom
      have hb : B = ∅ := card_eq_zero.mp (by simpa using hc.symm)
      simp [hb]
  | @insert x A hx ih =>
      intro hc hdom
      have hb : B.Nonempty := card_pos.mp (by simp only [card_insert_of_notMem hx] at hc; omega)
      obtain ⟨y, hy⟩ := hb
      have he : A.card = (B.erase y).card := by
        rw [card_erase_of_mem hy]
        rw [card_insert_of_notMem hx] at hc
        omega
      have hi := ih (B.erase y) he (fun z hz w hw =>
        hdom z (mem_insert_of_mem hz) w (mem_of_mem_erase hw))
      have hxy := hdom x (mem_insert_self x A) y hy
      rw [prod_insert hx, ← mul_prod_erase B f hy]
      exact mul_le_mul hxy hi (prod_nonneg (fun z hz => hf z)) (hf y)

lemma selected_product_max {α : Type*} [DecidableEq α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (A B : Finset α)
    (hc : A.card = B.card)
    (hdom : ∀ x ∈ B \ A, ∀ y ∈ A \ B, f x ≤ f y) :
    (∏ x ∈ B, f x) ≤ ∏ y ∈ A, f y := by
  have hdcard : (B \ A).card = (A \ B).card := card_sdiff_comm hc.symm
  have hp := all_factors_product_le f hf (B\A) (A\B) hdcard hdom
  have hm := mul_le_mul_of_nonneg_right hp
    (prod_nonneg (fun z (_ : z ∈ A ∩ B) => hf z))
  have ha := prod_sdiff (s₁ := A ∩ B) (s₂ := A) inter_subset_left (f := f)
  have hb := prod_sdiff (s₁ := A ∩ B) (s₂ := B) inter_subset_right (f := f)
  have hsa : A \ (A ∩ B) = A \ B := by ext z; simp; tauto
  have hsb : B \ (A ∩ B) = B \ A := by ext z; simp; tauto
  rw [hsa] at ha
  rw [hsb] at hb
  simpa only [ha, hb] using hm

theorem certificate_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hnonneg : ∀ i j, 0 ≤ R i j)
    (hanti : ∀ i, Antitone (R i)) (a v : ι → ℕ)
    (hc : (∑ i, a i) = ∑ i, v i) (ha : SelectedDominates R a) :
    (∏ x ∈ cells v, R x.1 x.2) ≤ ∏ x ∈ cells a, R x.1 x.2 := by
  apply selected_product_max (fun x : Sigma fun _ : ι => ℕ => R x.1 x.2)
    (fun x => hnonneg x.1 x.2) (cells a) (cells v)
  · simpa [cells_card] using hc
  · intro x hx y hy
    have hxv := (cells_mem v x).mp (mem_sdiff.mp hx).1
    have hxa : a x.1 ≤ x.2 := by
      simpa [cells_mem] using (mem_sdiff.mp hx).2
    have hya := (cells_mem a y).mp (mem_sdiff.mp hy).1
    exact (hanti x.1 hxa).trans (ha y.1 y.2 hya x.1)

theorem greedy_optimal {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hnonneg : ∀ i j, 0 ≤ R i j)
    (hanti : ∀ i, Antitone (R i)) (n : ℕ) (v : ι → ℕ)
    (hv : (∑ i, v i) = n) :
    (∏ x ∈ cells v, R x.1 x.2) ≤ ∏ x ∈ cells (greedy R n), R x.1 x.2 := by
  exact certificate_optimal R hnonneg hanti (greedy R n) v
    ((greedy_budget R n).trans hv.symm) (greedy_certificate R hanti n)

lemma gains_telescope {b c lam : ℝ} (h : Valid b c lam) (a : ℕ) :
    survive b c lam 1 * (∏ j ∈ range a, gain b c lam j) =
      survive b c lam (a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [prod_range_succ, ← mul_assoc, ih]
      unfold gain
      have hd := (survival_positive h (k := a+1) (by omega)).ne'
      field_simp [hd]

lemma actual_objective {ι : Type*} [Fintype ι]
    (b c lam : ι → ℝ) (h : ∀ i, Valid (b i) (c i) (lam i)) (a : ι → ℕ) :
    (∏ i, survive (b i) (c i) (lam i) (a i+1)) =
      (∏ i, survive (b i) (c i) (lam i) 1) *
        ∏ x ∈ cells a, gain (b x.1) (c x.1) (lam x.1) x.2 := by
  symm
  rw [cells, prod_sigma, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  exact gains_telescope (h i) (a i)

theorem optimal_site_allocation {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (b c lam : ι → ℝ) (h : ∀ i, Valid (b i) (c i) (lam i))
    (n : ℕ) (v : ι → ℕ) (hv : (∑ i, v i) = n) :
    designRisk b c lam
        (fun i => greedy (fun i => gain (b i) (c i) (lam i)) n i + 1) ≤
      designRisk b c lam (fun i => v i + 1) := by
  let R := fun i => gain (b i) (c i) (lam i)
  have ho := greedy_optimal R (fun i j => (gain_positive (h i) j).le)
    (fun i => gain_antitone (h i)) n v hv
  have hb : 0 ≤ ∏ i, survive (b i) (c i) (lam i) 1 :=
    prod_nonneg (fun i hi => (survival_positive (h i) (by omega)).le)
  have hm := mul_le_mul_of_nonneg_left ho hb
  rw [← actual_objective b c lam h v, ← actual_objective b c lam h (greedy R n)] at hm
  unfold designRisk collapse survive at *
  linarith

theorem balanced_allocation_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c lam : ℝ) (h : Valid b c lam) (a v : ι → ℕ)
    (hc : (∑ i, a i) = ∑ i, v i) (hbal : ∀ i l, a i ≤ a l+1) :
    designRisk (fun _ : ι => b) (fun _ => c) (fun _ => lam) (fun i => a i+1) ≤
      designRisk (fun _ : ι => b) (fun _ => c) (fun _ => lam) (fun i => v i+1) := by
  have ha : SelectedDominates (fun _ : ι => gain b c lam) a := by
    intro i j hj l
    exact gain_antitone h (show j ≤ a l by have := hbal i l; omega)
  have ho := certificate_optimal (fun _ : ι => gain b c lam)
    (fun _ j => (gain_positive h j).le) (fun _ => gain_antitone h) a v hc ha
  have hb : 0 ≤ ∏ _ : ι, survive b c lam 1 :=
    prod_nonneg (fun i hi => (survival_positive h (by omega)).le)
  have hm := mul_le_mul_of_nonneg_left ho hb
  rw [← actual_objective (fun _ : ι => b) (fun _ => c) (fun _ => lam) (fun _ => h) v,
    ← actual_objective (fun _ : ι => b) (fun _ => c) (fun _ => lam) (fun _ => h) a] at hm
  unfold designRisk collapse survive at *
  linarith

end MutationCollapse
