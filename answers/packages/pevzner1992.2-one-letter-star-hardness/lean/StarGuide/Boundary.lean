module

public import StarGuide.Weight

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {X : Type} {t r n d : ℕ}

theorem ordinary_min [Fintype X] {w : Words X n} (hw : apart d w)
    (A : Placement X n) :
    ordinary (packed X n) w ≤ ordinary A w := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  rw [packed_eq]
  exact aligned_lower A w x y hw

theorem ordinary_rigidity [Fintype X] {w : Words X n} (hw : apart d w)
    (x : X) (hx : w x = ∅) (A : Placement X n) :
    ordinary A w ≤ ordinary (packed X n) w ↔ ∀ y, A.col x = A.col y := by
  have hxy (u v : X) : unitCost (packed X n) w u v ≤ unitCost A w u v := by
    rw [packed_eq]
    exact aligned_lower A w u v hw
  constructor
  · intro h y
    apply zero_stem A w x y hx
    by_contra! hlt
    apply not_lt.mpr h
    refine sum_lt_sum (fun u _ => sum_le_sum (fun v _ => hxy u v)) ?_
    refine ⟨x,mem_univ _,sum_lt_sum (fun v _ => hxy x v) ⟨y,mem_univ _,?_⟩⟩
    rw [packed_eq]
    exact hlt
  · intro h
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    rw [packed_eq,ungapped_eq A w u v ((h u).symm.trans (h v))]

theorem light_apart {w : Words X n} (hw : distinctLight w) : apart 1 w := by
  exact ⟨hw.2,fun _ _ _ _ _ _ h => h⟩

theorem light_distance {w : Words X n} (hw : distinctLight w) {x y : X} (h : x ≠ y) :
    ham w x y = (↑(w x).card : ℤ) + (w y).card := by
  have hd : Disjoint (w x) (w y) := by
    rw [disjoint_left]
    intro i hi hj
    have he (z : X) (hz : i ∈ w z) : ({i} : Finset _ ) = w z :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hz) (by simpa using hw.2 z)
    exact h (hw.1 ((he x hi).symm.trans (he y hj)))
  rw [ham_formula,disjoint_iff_inter_eq_empty.mp hd]
  simp

theorem light_identity {w : Words (Node t r) n} (hw : distinctLight w) (p : Guide t r) :
    guideScore p (ham w) = lightScore p w := by
  let f (v : Vertex t r) := ((w (p (some v))).card : ℤ)
  let c := ((w (p none)).card : ℤ)
  have hs : spokeSum p (ham w) = leafCount t r * c + ∑ v, f v := by
    have he (v : Vertex t r) := light_distance hw (guide_distinct p v)
    unfold spokeSum
    simp_rw [he,sum_add_distrib]
    simp [leafCount,c,f]
  have hi : withinSum p (ham w) = 2 * ((r : ℤ) - 1) * ∑ v, f v := by
    rw [← endpoint_incidence f]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij,ite_eq_right hij]
      exact light_distance hw (leaf_distinct p b hij)
  have hn : ∑ u, ((w u).card : ℤ) = c + ∑ v, f v := by
    rw [← Equiv.sum_comp p (fun u => ((w u).card : ℤ)), Fintype.sum_option]
  rw [guideScore,hs,hi,lightScore,hn]
  unfold communicationWeight c
  ring

theorem light_optimal {w : Words (Node t r) n} (hw : distinctLight w)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r) :
    (∃ A, bestBits p A w) ↔ ∀ x, (w (p none)).card ≤ (w x).card := by
  have hn : 0 < leafCount t r := (parameter_bounds ht hr).1
  have hm : 0 < leafCount t r - r := by
    have ht' : (2 : ℤ) ≤ t := by exact_mod_cast ht
    have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr
    unfold leafCount
    nlinarith
  have hmono (p q : Guide t r) :
      guideScore p (ham w) ≤ guideScore q (ham w) ↔ (w (p none)).card ≤ (w (q none)).card := by
    rw [light_identity hw, light_identity hw, lightScore, lightScore]
    rw [mul_le_mul_iff_right₀ (by positivity),add_le_add_iff_left,mul_le_mul_iff_right₀ hm]
    exact Nat.cast_le
  constructor
  · rintro ⟨A,h⟩ x
    let q := Equiv.swap (none : Node t r) x
    have hc := (bit_lower ht hr p A (light_apart hw)).trans (h q (packed _ _))
    rw [unshifted_score _ _ _ (fun _ => rfl)] at hc
    simpa [q] using (hmono p q).mp hc
  · intro h
    refine ⟨packed _ _, fun q A => ?_⟩
    rw [unshifted_score _ _ _ (fun _ => rfl)]
    exact ((hmono p q).mpr (h _)).trans (bit_lower ht hr q A (light_apart hw))

end

end StarGuide
