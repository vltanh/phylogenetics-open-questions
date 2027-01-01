module

public import HammingPartitions.Model

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n k r : ℕ}

open Matrix

/-- A letter indicator in the full word space. -/
private def letter (w : Word k r) (t : Fin k) (a : Fin r) : ℝ :=
  if w t = a then 1 else 0

private lemma letter_bit (w : Word k r) (t : Fin k) (a : Fin r) : bit (letter w t a) := by
  by_cases h : w t = a <;> simp [letter, h, bit]

private def matchesAt (w z : Word k r) : ℝ := ∑ t, letter w t (z t)

private def design (x : Alignment n k r) : Matrix (Fin n) (Fin k × Fin r) ℝ :=
  fun i p => letter (x i) p.1 p.2

private lemma design_eval (x : Alignment n k r) (v : Coefficient k r) (i : Fin n) :
    (design x).mulVecLin v i = ev v (x i) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, design, letter, ite_mul, ev]

private lemma gram_entry (x : Alignment n k r) (i j : Fin n) :
    (design x * (design x)ᵀ) i j = matchesAt (x i) (x j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, design, matchesAt]
  apply Finset.sum_congr rfl
  intro t _
  simp [letter, mul_ite]

private lemma matches_count (x : Alignment n k r) (i j : Fin n) :
    matchesAt (x i) (x j) + hamming x i j = k := by
  rw [matchesAt, hamming, Finset.natCast_card_filter, ← Finset.sum_add_distrib]
  have h : ∀ t, letter (x i) t (x j t) + (if x i t ≠ x j t then 1 else 0) = 1 := by
    intro t
    by_cases he : x i t = x j t <;> simp [letter, he]
  simp_rw [h]
  simp

private lemma gram_range (x : Alignment n k r) :
    LinearMap.range (design x * (design x)ᵀ).mulVecLin = LinearMap.range (design x).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
        Matrix.rank_self_mul_transpose]

private lemma equal_matches {x y : Alignment n k r} (h : hamming x = hamming y) (i j : Fin n) :
    matchesAt (x i) (x j) = matchesAt (y i) (y j) := by
  have hi := matches_count x i j
  rw [h] at hi
  exact add_right_cancel (hi.trans (matches_count y i j).symm)

/-- Equal Hamming counts give the same space of sampled additive functions. -/
private lemma sampled_column {x y : Alignment n k r} (h : hamming x = hamming y)
    (t : Fin k) (a : Fin r) :
    ∃ v : Coefficient k r, ∀ i, ev v (x i) = letter (y i) t a := by
  have hg : design x * (design x)ᵀ = design y * (design y)ᵀ := by
    ext i j
    rw [gram_entry, gram_entry, equal_matches h]
  have hc : (design y).col (t, a) ∈ LinearMap.range (design x).mulVecLin := by
    rw [← gram_range, hg, gram_range, Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨v, hv⟩ := hc
  exact ⟨v, fun i => (design_eval x v i).symm.trans (congrFun hv i)⟩

private lemma eval_add (v u : Coefficient k r) (w : Word k r) :
    ev (v + u) w = ev v w + ev u w := by
  simp [ev, Finset.sum_add_distrib]

private lemma eval_sub (v u : Coefficient k r) (w : Word k r) :
    ev (v - u) w = ev v w - ev u w := by
  simp [ev, Finset.sum_sub_distrib]

private lemma eval_sum {ι : Type} [Fintype ι] (v : ι → Coefficient k r) (w : Word k r) :
    ev (∑ a, v a) w = ∑ a, ev (v a) w := by
  simp only [ev, Finset.sum_apply]
  exact Finset.sum_comm

/-- Restriction to a good sample determines every additive function. -/
private lemma extend_eq {x : Alignment n k r} (hx : good x) (v u : Coefficient k r)
    (h : ∀ i, ev v (x i) = ev u (x i)) (w : Word k r) : ev v w = ev u w := by
  have hz (i) : ev (v - u) (x i) = 0 := by rw [eval_sub, h, sub_self]
  have h₁ := hx (v - u) (fun i => Or.inl (hz i)) w
  have h₂ := hx ((v - u) + (v - u)) (fun i => Or.inl (by rw [eval_add, hz, zero_add])) w
  rw [eval_add] at h₂
  apply sub_eq_zero.mp
  rw [← eval_sub]
  rcases h₁ with h₁ | h₁
  · exact h₁
  · rcases h₂ with h₂ | h₂ <;> linarith

private lemma choose_letter (f : Fin r → ℝ) (hb : ∀ a, bit (f a)) (hs : ∑ a, f a = 1) :
    ∃ b, ∀ a, f a = if b = a then 1 else 0 := by
  classical
  have hcount : (Finset.univ.filter fun a => f a = 1).card = 1 := by
    suffices h : (((Finset.univ.filter fun a => f a = 1).card : ℕ) : ℝ) = 1 by
      exact_mod_cast h
    rw [Finset.natCast_card_filter]
    refine Eq.trans ?_ hs
    apply Finset.sum_congr rfl
    intro a _
    rcases hb a with ha | ha <;> simp [ha]
  obtain ⟨b, hsingle⟩ := Finset.card_eq_one.mp hcount
  refine ⟨b, fun a => ?_⟩
  have he : f a = 1 ↔ b = a := by
    simpa [eq_comm] using
      (show a ∈ (Finset.univ.filter fun a => f a = 1) ↔ a ∈ ({b} : Finset (Fin r)) by
        rw [hsingle])
  simp only [← he]
  rcases hb a with ha | ha <;> simp [ha]

private lemma column_sum {x y : Alignment n k r} (hk : 1 ≤ k) (hx : good x)
    (t : Fin k) (c : Fin r → Coefficient k r)
    (hc : ∀ a i, ev (c a) (x i) = letter (y i) t a) (w : Word k r) :
    ∑ a, ev (c a) w = 1 := by
  let unit : Coefficient k r := fun p => if p.1 = ⟨0, hk⟩ then 1 else 0
  have hu (z : Word k r) : ev unit z = 1 := by simp [ev, unit]
  rw [← eval_sum, ← hu w]
  apply extend_eq hx
  intro i
  rw [eval_sum, hu]
  simp_rw [hc]
  simp [letter]

/-- The extended output indicators select a unique letter for each word and site. -/
private lemma word_map {x y : Alignment n k r} (hk : 1 ≤ k) (hx : good x)
    (h : hamming x = hamming y) :
    ∃ (F : Word k r → Word k r) (c : Fin k → Fin r → Coefficient k r),
      (∀ i, F (x i) = y i) ∧ (∀ w t a, ev (c t a) w = letter (F w) t a) := by
  choose c hc using sampled_column h
  have hb (w : Word k r) (t : Fin k) (a : Fin r) : bit (ev (c t a) w) := by
    apply hx
    intro i
    rw [hc]
    exact letter_bit _ _ _
  choose F hF using fun w t =>
    choose_letter (fun a => ev (c t a) w) (hb w t) (column_sum hk hx t (c t) (hc t) w)
  refine ⟨F, c, ?_, hF⟩
  intro i
  funext t
  have ht := (hF (x i) t (y i t)).symm.trans (hc t (y i t) i)
  simpa [letter] using ht

private lemma matches_symm (w z : Word k r) : matchesAt w z = matchesAt z w := by
  apply Finset.sum_congr rfl
  intro t _
  simp [letter, eq_comm]

private lemma extend_matches {x : Alignment n k r} (hx : good x)
    {F : Word k r → Word k r} {c : Fin k → Fin r → Coefficient k r}
    (hc : ∀ w t a, ev (c t a) w = letter (F w) t a) (z : Word k r)
    (h : ∀ i, matchesAt (F (x i)) (F z) = matchesAt (x i) z) (w : Word k r) :
    matchesAt (F w) (F z) = matchesAt w z := by
  let v : Coefficient k r := ∑ t, c t (F z t)
  let u : Coefficient k r := fun p => if p.2 = z p.1 then 1 else 0
  have hv (q) : ev v q = matchesAt (F q) (F z) := by
    simp only [v, eval_sum, hc, matchesAt]
  change matchesAt (F w) (F z) = ev u w
  rw [← hv]
  apply extend_eq hx
  intro i
  rw [hv, h]
  rfl

/-- Match counts, hence Hamming distances, extend in each argument. -/
private lemma word_isometry {x y : Alignment n k r} (hx : good x)
    (h : hamming x = hamming y) {F : Word k r → Word k r}
    {c : Fin k → Fin r → Coefficient k r} (hF : ∀ i, F (x i) = y i)
    (hc : ∀ w t a, ev (c t a) w = letter (F w) t a) (w z : Word k r) :
    matchesAt (F w) (F z) = matchesAt w z := by
  apply extend_matches hx hc
  intro i
  rw [matches_symm (F (x i)), matches_symm (x i)]
  apply extend_matches hx hc
  intro j
  rw [hF, hF, equal_matches h]

private lemma matches_eq {w z : Word k r} (h : matchesAt w z = k) : w = z := by
  have hcard : (Finset.univ.filter fun t => w t = z t).card = k := by
    rw [matchesAt] at h
    simp only [letter, Finset.sum_boole] at h
    exact_mod_cast h
  have hall : (Finset.univ.filter fun t => w t = z t) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard])
  funext t
  have ht : t ∈ (Finset.univ.filter fun t => w t = z t) := by simp [hall]
  exact (Finset.mem_filter.mp ht).2

private lemma isometry_bijective {F : Word k r → Word k r}
    (h : ∀ w z, matchesAt (F w) (F z) = matchesAt w z) : Function.Bijective F := by
  apply Finite.injective_iff_bijective.mp
  intro w z hwz
  apply matches_eq
  rw [← h, hwz]
  simp [matchesAt, letter]

private lemma eval_change (v : Coefficient k r) (w : Word k r) (s : Fin k) (a : Fin r) :
    ev v (Function.update w s a) - ev v w = v (s, a) - v (s, w s) := by
  simp only [ev, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    simp [Function.update_of_ne hts]
  · simp

private lemma bit_step {a b c d : ℝ} (ha : bit a) (hb : bit b) (hc : bit c) (hd : bit d)
    (hne : a ≠ b) (h : a - b = c - d) : a = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num at *

/-- A nonzero increment of a Boolean additive function pins down both endpoint values. -/
private lemma one_site {v : Coefficient k r} (hb : ∀ w, bit (ev v w)) (s : Fin k)
    (a b : Fin r) (hne : v (s, a) ≠ v (s, b)) (w z : Word k r) (he : w s = z s) :
    ev v w = ev v z := by
  have step (u : Word k r) :
      ev v (Function.update u s a) - ev v (Function.update u s b) = v (s, a) - v (s, b) := by
    linarith only [eval_change v u s a, eval_change v u s b]
  have hdiff : ev v (Function.update w s a) ≠ ev v (Function.update w s b) := by
    rw [← sub_ne_zero, step]
    exact sub_ne_zero.mpr hne
  have hsame := bit_step (hb _) (hb _) (hb _) (hb _) hdiff ((step w).trans (step z).symm)
  have hw := eval_change v w s a
  rw [he] at hw
  linarith only [hsame, hw, eval_change v z s a]

/-- All indicators of one output position depend on the same input position. -/
private lemma site_dependence {F : Word k r → Word k r}
    {c : Fin k → Fin r → Coefficient k r} (hsurj : Function.Surjective F)
    (hc : ∀ w t a, ev (c t a) w = letter (F w) t a) (t : Fin k)
    (a b : Fin r) (hab : a ≠ b) :
    ∃ s, ∀ w z : Word k r, w s = z s → F w t = F z t := by
  obtain ⟨u, hu⟩ := hsurj (fun _ => a)
  obtain ⟨v, hv⟩ := hsurj (fun _ => b)
  have hdiff : ev (c t a) u ≠ ev (c t a) v := by
    rw [hc, hc]
    simp [letter, hu, hv, hab.symm]
  have hvar : ∃ s, c t a (s, u s) ≠ c t a (s, v s) := by
    by_contra! hs
    exact hdiff (Finset.sum_congr rfl (fun s _ => hs s))
  obtain ⟨s, hs⟩ := hvar
  have hb (w) : bit (ev (c t a) w) := by
    rw [hc]
    exact letter_bit _ _ _
  have freeze (w : Word k r) : F (Function.update w s (u s)) t = a := by
    have h := one_site hb s _ _ hs (Function.update w s (u s)) u (Function.update_self ..)
    rw [hc, hc] at h
    simpa [letter, hu] using h
  refine ⟨s, fun w z he => ?_⟩
  have hfixed :
      ev (c t (F w t)) (Function.update w s (u s)) =
      ev (c t (F w t)) (Function.update z s (u s)) := by
    rw [hc, hc]
    simp only [letter, freeze]
  have hsame : ev (c t (F w t)) w = ev (c t (F w t)) z := by
    have hw := eval_change (c t (F w t)) w s (u s)
    rw [he] at hw
    linarith only [hw, hfixed, eval_change (c t (F w t)) z s (u s)]
  rw [hc, hc] at hsame
  simpa [letter, eq_comm] using hsame

private lemma site_surjective {F : Word k r → Word k r} (hinj : Function.Injective F)
    (s : Fin k → Fin k) (hs : ∀ t, ∀ w z : Word k r, w (s t) = z (s t) → F w t = F z t)
    (a b : Fin r) (hab : a ≠ b) : Function.Surjective s := by
  intro u
  by_contra! h
  let w : Word k r := fun _ => a
  have he : F w = F (Function.update w u b) := by
    funext t
    exact hs t _ _ (Function.update_of_ne (h t) b w).symm
  exact hab ((congrFun (hinj he) u).trans (Function.update_self ..))

private lemma isometry_orbit {x y : Alignment n k r} {F : Word k r → Word k r}
    {c : Fin k → Fin r → Coefficient k r} (hr : 2 ≤ r)
    (hF : ∀ i, F (x i) = y i) (hc : ∀ w t a, ev (c t a) w = letter (F w) t a)
    (hbij : Function.Bijective F) : sameOrbit x y := by
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, hr⟩
  have hab : a ≠ b := by simp [a, b]
  choose s hs using fun t => site_dependence hbij.2 hc t a b hab
  let sites := Equiv.ofBijective s
    (Finite.surjective_iff_bijective.mp (site_surjective hbij.1 s hs a b hab))
  let relabel : Fin k → Fin r → Fin r := fun t d => F (fun _ => d) t
  have repr (t) (w : Word k r) : F w t = relabel t (w (s t)) := hs t w (fun _ => w (s t)) rfl
  have onto (t) : Function.Surjective (relabel t) := by
    intro d
    obtain ⟨w, hw⟩ := hbij.2 (fun _ => d)
    exact ⟨w (s t), (repr t w).symm.trans (congrFun hw t)⟩
  refine ⟨sites, fun t => Equiv.ofBijective (relabel t)
    (Finite.surjective_iff_bijective.mp (onto t)), ?_⟩
  intro i t
  exact (congrFun (hF i) t).symm.trans (repr t (x i))

/-- On a good sample, equal Hamming counts determine the alignment up to
site order and independent letter permutations. Paper `lem:orbit`. -/
theorem hamming_identifies_partitions (x : Alignment n k r)
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hx : good x) : identified x := by
  intro y h
  obtain ⟨F, c, hF, hc⟩ := word_map hk hx h
  exact isometry_orbit hr hF hc (isometry_bijective (word_isometry hx h hF hc))

end HammingPartitions
