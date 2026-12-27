import NormalizedSP.Defs

namespace NormalizedSP

variable {R : Type*} (d : R → R → ℕ)

theorem cross_append_left (a b c : List R) :
    crossCost d (a ++ b) c = crossCost d a c + crossCost d b c := by
  simp [crossCost, List.map_append, List.sum_append]

theorem cross_append_right (a b c : List R) :
    crossCost d a (b ++ c) = crossCost d a b + crossCost d a c := by
  induction a with
  | nil => simp [crossCost]
  | cons x xs ih =>
      simp only [crossCost, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append] at *
      omega

theorem cross_symmetric (hs : ∀ x y, d x y = d y x) (a b : List R) :
    crossCost d a b = crossCost d b a := by
  induction a with
  | nil => simp [crossCost]
  | cons x xs ih =>
      rw [show x :: xs = [x] ++ xs from rfl,
        cross_append_left, cross_append_right, ih]
      congr 1
      simp [crossCost, hs]

theorem pair_append (a b : List R) :
    pairCost d (a ++ b) = pairCost d a + pairCost d b + crossCost d a b := by
  induction a with
  | nil => simp [pairCost, crossCost]
  | cons x xs ih =>
      simp only [List.cons_append, pairCost, List.map_append, List.sum_append,
        crossCost, List.map_cons, List.sum_cons] at *
      omega

theorem pair_replicate (hz : ∀ x, d x x = 0) (n : ℕ) (x : R) :
    pairCost d (List.replicate n x) = 0 := by
  induction n with
  | zero => simp [pairCost]
  | succ n ih => simp [List.replicate_succ, pairCost, hz, ih]

theorem cross_replicate (n : ℕ) (x : R) (a : List R) :
    crossCost d (List.replicate n x) a = n * (a.map (d x)).sum := by
  simp [crossCost]

theorem exists_minimum (f : R → ℕ) (xs : List R) (hne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, f x ≤ f y := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
      by_cases ht : xs = []
      · subst xs
        exact ⟨x, by simp, by simp⟩
      · obtain ⟨z, hz, hmin⟩ := ih ht
        by_cases hxz : f x ≤ f z
        · refine ⟨x, by simp, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact le_rfl
          · exact hxz.trans (hmin y hy)
        · refine ⟨z, by simp [hz], ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · exact hmin y hy

theorem length_mul_le_sum (f : R → ℕ) (a : ℕ) (xs : List R)
    (h : ∀ x ∈ xs, a ≤ f x) : xs.length * a ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      nlinarith

/-- Copying one representative of a class never needs to increase total cost.
    The preceding and following rows are entirely arbitrary and remain fixed. -/
theorem synchronize_one (hs : ∀ x y, d x y = d y x)
    (hz : ∀ x, d x x = 0) (pre g post : List R) (hne : g ≠ []) :
    ∃ x ∈ g, pairCost d (pre ++ List.replicate g.length x ++ post) ≤
      pairCost d (pre ++ g ++ post) := by
  let f : R → ℕ := fun x => ((pre ++ post).map (d x)).sum
  obtain ⟨x, hx, hmin⟩ := exists_minimum f g hne
  have havg := length_mul_le_sum f (f x) g hmin
  have hc : crossCost d (List.replicate g.length x) (pre ++ post) ≤
      crossCost d g (pre ++ post) := by
    simpa [cross_replicate, crossCost, f] using havg
  refine ⟨x, hx, ?_⟩
  have hcg := cross_symmetric d hs pre g
  have hcr := cross_symmetric d hs pre (List.replicate g.length x)
  simp only [cross_append_right] at hc
  simp only [pair_append, cross_append_left, pair_replicate d hz]
  omega

/-- Full duplicate synchronization by a finite sequence of actual row copies. -/
theorem synchronize_all (hs : ∀ x y, d x y = d y x)
    (hz : ∀ x, d x x = 0) (groups : List (List R))
    (hne : ∀ g ∈ groups, g ≠ []) (pre : List R) :
    ∃ out, Synchronized groups out ∧
      pairCost d (pre ++ out) ≤ pairCost d (pre ++ groups.flatten) := by
  induction groups generalizing pre with
  | nil => exact ⟨[], Synchronized.nil, by simp⟩
  | cons g gs ih =>
      obtain ⟨x, hx, hone⟩ := synchronize_one d hs hz pre g gs.flatten
        (hne g (by simp))
      obtain ⟨ys, hys, hcost⟩ := ih (fun z hz => hne z (by simp [hz]))
        (pre ++ List.replicate g.length x)
      refine ⟨List.replicate g.length x ++ ys, Synchronized.cons hx hys, ?_⟩
      simp only [List.flatten_cons, List.append_assoc] at *
      exact hcost.trans hone

theorem map_constant {W : Type*} (decode : R → W) (g : List R) (x : R)
    (hall : ∀ y ∈ g, decode y = decode x) :
    g.map decode = List.replicate g.length (decode x) := by
  induction g with
  | nil => simp
  | cons y ys ih =>
      simp [hall y (by simp), ih (fun z hz => hall z (by simp [hz])),
        List.replicate_succ]

/-- A synchronized witness spells exactly the same input words, in the same order. -/
theorem synchronized_preserves_input {W : Type*} (decode : R → W)
    {groups : List (List R)} {out : List R} (h : Synchronized groups out)
    (hall : ∀ g ∈ groups, ∀ x ∈ g, ∀ y ∈ g, decode x = decode y) :
    out.map decode = groups.flatten.map decode := by
  induction h with
  | nil => simp
  | @cons g gs x ys hx hrest ih =>
      have hg := map_constant decode g x
        (fun y hy => hall g (by simp) y hy x hx)
      have ht := ih (fun z hz => hall z (by simp [hz]))
      simp [List.flatten_cons, List.map_append, ht, hg]

theorem hamming_symmetric {A : Type*} [DecidableEq A] {n : ℕ}
    (a b : Fin n → A) : hamming a b = hamming b a := by
  apply Finset.sum_congr rfl
  intro i hi
  simp [discrete, eq_comm]

theorem hamming_zero {A : Type*} [DecidableEq A] {n : ℕ}
    (a : Fin n → A) : hamming a a = 0 := by simp [hamming, discrete]

theorem hamming_eq_zero_iff {A : Type*} [DecidableEq A] {n : ℕ}
    (a b : Fin n → A) : hamming a b = 0 ↔ a = b := by
  constructor
  · intro h
    funext i
    have hz : discrete (a i) (b i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (by simp)
    simpa [discrete] using hz
  · rintro rfl
    exact hamming_zero a

end NormalizedSP
