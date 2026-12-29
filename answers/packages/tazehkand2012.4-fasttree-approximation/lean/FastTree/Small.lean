module

public import FastTree.Orbit

@[expose] public section

namespace FastTree

set_option maxHeartbeats 1000000 in
/-- Order the labels so that ab is first, and ac or cd second.
The input rows on abc, abd, acd, bcd list the close pairs in lexicographic order. -/
theorem four_bound (u v w x y z p q r s t l : ℤ)
    (nonneg : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ l)
    (binary : u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
      p ≤ 1 ∧ q ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧ t ≤ 1 ∧ l ≤ 1)
    (used : 0 < u+v+w+x+y+z+p+q+r)
    (ab ac ad bc bd cd : ℤ)
    (scores : ab = u-v-w+x-y-z ∧ ac = v-u-w+p-q-r ∧ ad = y-x-z+q-p-r ∧
      bc = w-u-v+s-t-l ∧ bd = z-x-y+t-s-l ∧ cd = r-p-q+l-s-t)
    (alg : ℤ)
    (run : (ab ≥ ac ∧ ac ≥ ad ∧ ac ≥ bc ∧ ac ≥ bd ∧ ac ≥ cd ∧ alg = u+x+p+s) ∨
      (ab ≥ cd ∧ cd ≥ ac ∧ cd ≥ ad ∧ cd ≥ bc ∧ cd ≥ bd ∧ alg = u+x+r+l))
    (A B C D : ℤ)
    (resolved : A ≤ 1 ∧ B ≤ 1 ∧ C ≤ 1 ∧ D ≤ 1)
    (present : A ≤ u+v+w ∧ B ≤ x+y+z ∧ C ≤ p+q+r ∧ D ≤ s+t+l)
    (nested : A+B+C ≤ 2+u+w+y+z+p) :
    A+B+C+D ≤ 3*alg := by
  rcases run with run | run
  · have pos : 1 ≤ alg := by grind (liaSteps := 100000) only
    by_cases h : alg = 1
    · have h' : A ≤ 0 ∨ B ≤ 0 ∨ C ≤ 0 ∨ D ≤ 0 ∨ u+w+y+z+p = 0 := by
        grind (liaSteps := 200000) only
      clear scores run binary nonneg used present
      omega
    · clear scores run binary nonneg used present
      omega
  · have pos : 1 ≤ alg := by grind (liaSteps := 100000) only
    by_cases h : alg = 1
    · have h' : A ≤ 0 ∨ B ≤ 0 ∨ C ≤ 0 ∨ D ≤ 0 := by grind (liaSteps := 200000) only
      clear scores run binary nonneg used present
      omega
    · clear scores run binary nonneg used present
      omega


private theorem row_bounds {V : Type*} [Fintype V] {H : Hierarchy V} (ht : IsTree H)
    (a b c : V) (u v w : ℤ) (h : 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ 0 ≤ w ∧ w ≤ 1) :
    row H a b c u v w ≤ 1 ∧ row H a b c u v w ≤ u+v+w ∧
    (0 < row H a b c u v w → v+w = 0 → Displays H a b c) ∧
    (0 < row H a b c u v w → u+w = 0 → Displays H a c b) := by
  classical
  have h₁ (e : Displays H a b c) := displays_incompatible ht e
  have h₂ (e : Displays H a b c) := displays_incompatible ht (displays_swap e)
  have h₃ (e : Displays H a c b) (f : Displays H b c a) :=
    displays_incompatible ht (displays_swap e) (displays_swap f)
  unfold row
  split_ifs <;> grind only

theorem row_transitive {V : Type*} [Fintype V] {H : Hierarchy V} (ht : IsTree H)
    (a b c d : V) (h : Displays H a c b) (g : Displays H a b d) : Displays H a c d := by
  obtain ⟨C, hc, ha, hi, hb⟩ := h
  obtain ⟨D, hd, hx, hy, hz⟩ := g
  refine ⟨D, hd, hx, ?_, hz⟩
  rcases ht.2.2 _ hc _ hd with h|h|h
  · exact h hi
  · exact False.elim (hb (h hy))
  · exact False.elim (Finset.disjoint_left.mp h ha hx)

theorem three_exact (u v w : ℤ) (h : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1)
    (used : 0 < u+v+w) (run : u-v-w ≥ v-u-w ∧ u-v-w ≥ w-u-v) : u = 1 := by
  omega

theorem four_approximation {V : Type*} [Fintype V] {H : Hierarchy V} (ht : IsTree H)
    (a b c d : V) (u v w x y z p q r s t l : ℤ)
    (nonneg : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ l)
    (binary : u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
      p ≤ 1 ∧ q ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧ t ≤ 1 ∧ l ≤ 1)
    (used : 0 < u+v+w+x+y+z+p+q+r)
    (ab ac ad bc bd cd : ℤ)
    (scores : ab = u-v-w+x-y-z ∧ ac = v-u-w+p-q-r ∧ ad = y-x-z+q-p-r ∧
      bc = w-u-v+s-t-l ∧ bd = z-x-y+t-s-l ∧ cd = r-p-q+l-s-t)
    (alg : ℤ)
    (run : (ab ≥ ac ∧ ac ≥ ad ∧ ac ≥ bc ∧ ac ≥ bd ∧ ac ≥ cd ∧ alg = u+x+p+s) ∨
      (ab ≥ cd ∧ cd ≥ ac ∧ cd ≥ ad ∧ cd ≥ bc ∧ cd ≥ bd ∧ alg = u+x+r+l))
    : row H a b c u v w + row H a b d x y z + row H a c d p q r + row H b c d s t l ≤ 3*alg := by
  obtain ⟨hA, pA, _, eA⟩ := row_bounds ht a b c u v w (by grind only)
  obtain ⟨hB, pB, eB, _⟩ := row_bounds ht a b d x y z (by grind only)
  obtain ⟨hC, pC, _, _⟩ := row_bounds ht a c d p q r (by grind only)
  obtain ⟨hD, pD, _, _⟩ := row_bounds ht b c d s t l (by grind only)
  refine four_bound u v w x y z p q r s t l nonneg binary used ab ac ad bc bd cd scores alg run
    _ _ _ _ ⟨hA,hB,hC,hD⟩ ⟨pA,pB,pC,pD⟩ ?_
  clear run scores
  by_contra! h
  have ha := eA (by omega) (by omega)
  have hb := eB (by omega) (by omega)
  have hc := row_transitive ht a b c d ha hb
  have e : row H a c d p q r = p := by
    simp [row, hc, displays_incompatible ht hc, displays_incompatible ht (displays_swap hc)]
  omega

theorem four_sharp :
    ∃ H : Hierarchy (Fin 4), IsTree H ∧
      row H 0 1 2 0 1 0 + row H 0 1 3 1 0 0 + row H 0 2 3 0 1 0 + row H 1 2 3 0 1 0 = 3 ∧
      ∀ T : Hierarchy (Fin 4), IsTree T →
      row T 0 1 2 0 1 0 + row T 0 1 3 1 0 0 + row T 0 2 3 0 1 0 + row T 1 2 3 0 1 0 ≤ 3 := by
  let L (i : Fin 4) := if i = 2 then 3 else if i = 3 then 2 else i.val
  refine ⟨levels L, levels_isTree _, ?_, ?_⟩
  · have ha := levels_displays L 0 1 3 1 (by unfold L; decide) (by unfold L; decide) (by unfold L; decide)
    have hb := levels_displays L 0 3 2 2 (by unfold L; decide) (by unfold L; decide) (by unfold L; decide)
    have hc := levels_displays L 1 3 2 2 (by unfold L; decide) (by unfold L; decide) (by unfold L; decide)
    have hd := displays_incompatible (levels_isTree L) (levels_displays L 0 1 2 1 (by unfold L; decide) (by unfold L; decide) (by unfold L; decide))
    simp [row, ha, hb, hc, hd]
  · intro T ht
    exact four_approximation ht 0 1 2 3 0 1 0 1 0 0 0 1 0 0 1 0 (by decide) (by decide)
      (by decide) 0 0 0 (-2) 0 (-2) (by decide) 1 (by decide)

/-- If a is unused, the requests bd|c and cd|b give zero on the prefix ab, ac. -/
theorem unused_leaf :
    ∃ H : Hierarchy (Fin 4), IsTree H ∧ row H 1 2 3 0 1 1 = 1 ∧
      (∀ T : Hierarchy (Fin 4), IsTree T → row T 1 2 3 0 1 1 ≤ 1) ∧
      row (levels (fun i : Fin 4 => i.val)) 1 2 3 0 1 1 = 0 := by
  let L (i : Fin 4) := if i = 2 then 3 else if i = 3 then 2 else i.val
  have h := levels_displays L 1 3 2 2 (by unfold L; decide) (by unfold L; decide) (by unfold L; decide)
  have g := levels_displays (fun i : Fin 4 => i.val) 1 2 3 2 (by decide) (by decide) (by decide)
  refine ⟨levels L, levels_isTree _, ?_, ?_, ?_⟩
  · have e : ¬Displays (levels L) 2 3 1 := fun k =>
      displays_incompatible (levels_isTree _) (displays_swap h) (displays_swap k)
    simp [row, h, e]
  · intro T ht
    exact (row_bounds ht 1 2 3 0 1 1 (by decide)).1
  · simp [row, displays_incompatible (levels_isTree _) g,
      displays_incompatible (levels_isTree _) (displays_swap g)]

end FastTree
