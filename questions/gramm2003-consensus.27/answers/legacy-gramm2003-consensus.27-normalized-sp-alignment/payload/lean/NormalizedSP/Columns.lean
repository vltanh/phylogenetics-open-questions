import NormalizedSP.Bellman

namespace NormalizedSP

def advances {A : Type*} : Option A → ℕ
  | none => 0
  | some _ => 1

def projectColumn {A : Type*} [DecidableEq A] {m : ℕ}
    (c : Fin m → Option A) (i j : Fin m) : DriftStep :=
  ⟨advances (c i), advances (c j), columnCost (List.ofFn c)⟩

theorem column_projection_legal {A : Type*} [DecidableEq A] {m : ℕ}
    (c : Fin m → Option A) (i j : Fin m) : LegalStep m (projectColumn c i j) := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : c i <;> simp [projectColumn, advances, h]
  · cases h : c j <;> simp [projectColumn, advances, h]
  · intro h
    have hneq : c i ≠ c j := by
      intro he
      exact h (by simp [projectColumn, he])
    have hi : c i ∈ List.ofFn c := List.mem_ofFn.mpr ⟨i, rfl⟩
    have hj : c j ∈ List.ofFn c := List.mem_ofFn.mpr ⟨j, rfl⟩
    have hb := nonconstant_column_lower (List.ofFn c) ⟨c i, hi, c j, hj, hneq⟩
    simpa [projectColumn] using hb

/-- Literal columns, every prefix, every pair of rows; no stochastic assumptions. -/
theorem alignment_prefix_band {A : Type*} [DecidableEq A] {m : ℕ}
    (K : ℕ) (hm : 2 ≤ m) (pre post : List (Fin m → Option A))
    (hcost : ((pre ++ post).map fun c => columnCost (List.ofFn c)).sum ≤ K)
    (i j : Fin m) :
    (drift (pre.map fun c => projectColumn c i j)).natAbs ≤ K / (m - 1) := by
  apply prefix_band m K hm
    (pre.map fun c => projectColumn c i j)
    (post.map fun c => projectColumn c i j)
  · intro s hs
    rw [← List.map_append] at hs
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hs
    exact column_projection_legal c i j
  · simpa [traceCost, List.map_append, List.map_map, Function.comp_def, projectColumn] using hcost

theorem list_sum_finset_swap {R I : Type*} [Fintype I] (xs : List R)
    (f : R → I → ℕ) :
    (xs.map fun x => ∑ i, f x i).sum = ∑ i, (xs.map fun x => f x i).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Finset.sum_add_distrib]

/-- The row-pair and column definitions are exactly the same SP-Hamming objective. -/
theorem row_column_identity {A : Type*} [DecidableEq A] {n : ℕ}
    (rows : List (Fin n → A)) :
    pairCost hamming rows = ∑ j, columnCost (rows.map fun r => r j) := by
  induction rows with
  | nil => simp [pairCost, columnCost]
  | cons r rows ih =>
      simp only [pairCost, List.map_cons, columnCost]
      have hswap := list_sum_finset_swap rows (fun x j => discrete (r j) (x j))
      change (rows.map (hamming r)).sum = _ at hswap
      rw [hswap, ih, ← Finset.sum_add_distrib]
      simp only [List.map_map, Function.comp_def, columnCost]

theorem weighted_cross_expansion {R : Type*} (d : R → R → ℕ)
    (w : ℕ) (x : R) (ys : List (ℕ × R)) :
    crossCost d (List.replicate w x) (expand ys) =
      w * (ys.map fun z => z.1 * d x z.2).sum := by
  rw [cross_replicate]
  congr 1
  induction ys with
  | nil => simp [expand]
  | cons y ys ih =>
      rcases y with ⟨v, y⟩
      simp [expand, List.map_append, List.sum_append, ih]

theorem weighted_expansion {R : Type*} (d : R → R → ℕ)
    (hz : ∀ x, d x x = 0) (ys : List (ℕ × R)) :
    pairCost d (expand ys) = weightedCost d ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      rcases y with ⟨w, x⟩
      simp only [expand, pair_append, pair_replicate d hz,
        weighted_cross_expansion, ih, weightedCost]
      omega

theorem sum_map_mono {R : Type*} (f g : R → ℕ) (xs : List R)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons]
      omega

theorem distinct_weighted_lower {R : Type*} (d : R → R → ℕ)
    (ys : List (ℕ × R))
    (hd : ys.Pairwise (fun a b => 1 ≤ d a.2 b.2)) :
    interMass (ys.map Prod.fst) ≤ weightedCost d ys := by
  induction ys with
  | nil => simp [interMass, weightedCost]
  | cons x ys ih =>
      rcases x with ⟨w, x⟩
      obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hd
      have hs := sum_map_mono Prod.fst (fun z : ℕ × R => z.1 * d x z.2) ys
        (fun y hy => by have hh := hx y hy; nlinarith)
      have htail := ih ht
      simp only [List.map_cons, interMass, weightedCost]
      nlinarith

/-- All ingredients of the effective-class bound for a synchronized alignment. -/
theorem synchronized_class_bound {R : Type*} (d : R → R → ℕ)
    (ys : List (ℕ × R)) (K : ℕ)
    (hw : ∀ z ∈ ys, 1 ≤ z.1) (hq : 2 ≤ ys.length)
    (hd : ys.Pairwise (fun a b => 1 ≤ d a.2 b.2))
    (hcost : weightedCost d ys ≤ K) :
    ys.length ≤ 2 * (K / ((ys.map Prod.fst).sum - 1)) + 1 := by
  have hw' : ∀ w ∈ ys.map Prod.fst, 1 ≤ w := by
    intro w h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact hw z hz
  have hm := positive_mass (ys.map Prod.fst) hw'
  rw [List.length_map] at hm
  have hl := interclass_linear_lower (ys.map Prod.fst) hw' (by simpa using hq)
  have hd' := distinct_weighted_lower d ys hd
  apply class_bound ys.length (ys.map Prod.fst).sum K (hq.trans hm)
  simp only [List.length_map] at hl
  omega

/-- Distinct decoded words force a positive Hamming distance on their padded rows. -/
theorem distinct_decoding_hamming {A W : Type*} [DecidableEq A] {n : ℕ}
    (decode : (Fin n → A) → W) (a b : Fin n → A)
    (h : decode a ≠ decode b) : 1 ≤ hamming a b := by
  by_contra hb
  have hz : hamming a b = 0 := by omega
  have he := (hamming_eq_zero_iff a b).mp hz
  exact h (congrArg decode he)

end NormalizedSP
