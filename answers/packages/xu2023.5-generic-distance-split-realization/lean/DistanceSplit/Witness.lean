module

public import DistanceSplit.Bridge
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace DistanceSplit.Gate

open Finset

/-- `lem:network` The state code enumerates independent binary choices bijectively. -/
theorem choices :
    (∀ a b c : Bool, ∃ s, pick s = (a,b,c)) ∧
    ∀ s t, pick s = pick t → s = t := by
  decide

set_option maxHeartbeats 2000000 in
/-- `lem:network` Parent choices, vertex degrees and length signs certify the binary network. -/
theorem binary :
    (∀ s v, v ≠ 0 → par s v < v) ∧
    (∀ v, (parents v).length = if v = 0 then 0 else if Hybrid v then 2 else 1) ∧
    (∀ v, (children v).length = if 11 ≤ v then 0 else if Hybrid v then 1 else 2) ∧
    (∀ v, 11 ≤ v ↔ ∃ i, taxon i = v) ∧
    (∀ v, v ≠ 0 → 0 < lengths false v) ∧
    (∀ v, lengths true v = 0 ↔ v = 0 ∨ Hybrid v) := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- `lem:network` A cycle cover and the core rank certify a level-three blob with the root as lowest stable ancestor. -/
theorem level :
    core.Nodup ∧ core.length + 1 = 11 + 3 ∧
    (∀ u v, (u,v) ∈ core ↔ v ≠ 0 ∧ v < 11 ∧ ∃ s, par s v = u) ∧
    (∀ C ∈ cycles, C.Nodup ∧ 3 ≤ C.length ∧
      ∀ e ∈ steps C, e ∈ core ∨ e.swap ∈ core) ∧
    (∀ e ∈ core, ∃ C ∈ cycles, e ∈ steps C ∨ e.swap ∈ steps C) ∧
    (∀ s, path s (taxon 0) = [11,3,1] ∧ path s (taxon 1) = [12,2]) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · intro C h
    simp [cycles] at h
    rcases h with rfl | rfl | rfl <;> decide
  · decide
  · decide

/-- `lem:network` The ancestor lists satisfy the parent recurrence with nonnegative masses. -/
theorem valid (zipped : Bool) : Valid (witness zipped) := by
  refine ⟨?_, ?_, ?_⟩
  · change ∀ s, path s 0 = []
    decide
  · change ∀ s v, v ≠ 0 → path s v = v :: path s (par s v)
    decide
  intro s v
  change 0 ≤ (lengths zipped v : ℝ) / 8
  positivity

set_option maxHeartbeats 5000000 in
/-- `lem:matrix` The weighted distance numerators are eight times the displayed integer table. -/
theorem switched_table : ∀ z i j, total z i j = 8 * tab i j := by
  decide

/-- `lem:matrix` Both length assignments realize the same exact real table. -/
theorem distance_table (zipped : Bool) : distance (witness zipped) = metric := by
  funext i j
  have ht := congrArg (Nat.cast : ℕ → ℝ) (switched_table zipped i j)
  simp only [total, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at ht
  unfold distance metric
  change (∑ s : State, ∑ v : Vertex, (lengths zipped v : ℝ) / 8 *
    δ (fun k => decide (v ∈ path s (taxon k))) i j) = _
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [ht]
  ring

set_option maxHeartbeats 2000000 in
/-- `lem:retained` The quartet inequalities for abcd versus ef are strict. -/
theorem strict_table : ∀ x y z w, x ≠ y → z ≠ w → target x = target y →
    target z = target w → target x ≠ target z →
    tab x y + tab z w < tab x z + tab y w ∧
    tab x z + tab y w = tab x w + tab y z := by
  decide

/-- `lem:retained` The split passes the four-point and compatibility tests. -/
theorem retained : Retained metric := by
  constructor
  · intro x y z w h₁ h₂ h₃ h₄ h₅
    obtain ⟨h,h'⟩ := strict_table x y z w h₁ h₂ h₃ h₄ h₅
    unfold metric
    constructor
    · exact_mod_cast h.le
    exact_mod_cast h'
  intro c hc
  by_cases h : c 4 = c 5
  · exact Or.inl h
  have aux (x y : Six) (hx : target x = false) (hy : target y = false) : c x = c y := by
    by_contra hxy
    have he : x ≠ y := fun e => hxy (congrArg c e)
    have hq : c x = c 4 ∧ c y = c 5 ∨ c x = c 5 ∧ c y = c 4 :=
      (show ∀ a b d e : Bool, a ≠ b → d ≠ e → a = d ∧ b = e ∨ a = e ∧ b = d by decide)
        _ _ _ _ hxy h
    rcases hq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have ht := (strict_table x y 4 5 he (by decide) (hx.trans hy.symm) rfl (by rw [hx]; decide)).1
      have hf := (hc x 4 y 5 (by intro e; rw [e] at hx; contradiction)
        (by intro e; rw [e] at hy; contradiction) h₁ h₂ hxy).1
      unfold metric at hf
      exact ht.not_ge (by exact_mod_cast hf)
    have ht := (strict_table x y 5 4 he (by decide) (hx.trans hy.symm) rfl (by rw [hx]; decide)).1
    have hf := (hc x 5 y 4 (by intro e; rw [e] at hx; contradiction)
      (by intro e; rw [e] at hy; contradiction) h₁ h₂ hxy).1
    unfold metric at hf
    exact ht.not_ge (by exact_mod_cast hf)
  exact Or.inr ⟨aux 0 1 rfl rfl, aux 1 2 rfl rfl, aux 2 3 rfl rfl⟩

/-- `lem:separate` The table gives opposite sides 216 and 214. -/
theorem separates : Left metric = 216 ∧ Right metric = 214 := by
  have hl : Left tab = 216 := by decide
  have hr : Right tab = 214 := by decide
  unfold Left at hl
  unfold Right at hr
  unfold Left Right metric
  dsimp only at hl hr ⊢
  constructor
  · exact_mod_cast hl
  exact_mod_cast hr

/-- `cor:radius` Any law with the bridge incurs uniform error at least one eleventh. -/
theorem separation_radius {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (N : Forest V S) (hv : Valid N) (hb : Bridge N)
    (r : ℝ) (hr : Near (distance N) metric r) : 1 / 11 ≤ r := by
  have hi := bridge_bound N hv hb
  obtain ⟨hl,hu⟩ := separates
  have h (i j : Six) := abs_le.mp (hr i j)
  unfold Left Right at hi
  unfold Left at hl
  unfold Right at hu
  dsimp only at hi hl hu
  linarith only [hi, hl, hu, (h 1 2).1, (h 1 3).1, (h 2 3).1, (h 4 5).1,
    (h 0 4).1, (h 0 5).1, (h 0 1).2, (h 0 2).2, (h 0 3).2,
    (h 1 4).2, (h 1 5).2, (h 2 4).2, (h 2 5).2, (h 3 4).2, (h 3 5).2]

/-- `thm:counter` Neither length assignment admits an equivalent switched-tree law with the bridge. -/
theorem counterexample (zipped : Bool) :
    Valid (witness zipped) ∧ Retained (distance (witness zipped)) ∧
    ∀ {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] (N : Forest V S),
      Valid N → Bridge N → distance N ≠ distance (witness zipped) := by
  rw [distance_table]
  refine ⟨valid zipped,retained,?_⟩
  intro V S _ _ _ N hv hb he
  have h := bridge_bound N hv hb
  rw [he,separates.1,separates.2] at h
  norm_num at h

end DistanceSplit.Gate
