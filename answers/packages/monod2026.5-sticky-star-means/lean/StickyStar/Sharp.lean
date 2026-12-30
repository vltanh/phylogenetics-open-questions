module

public import StickyStar.Triangles

@[expose] public section
namespace StickyStar
open Finset
noncomputable section

variable {X : Type*} [Fintype X]

def rowCost (v : Array X) (r : X) : ℝ := by
  classical
  exact ∑ a, ∑ b, if Active r a b then max 0 (v r a - v r b) else 0

private theorem cost_pos (v : Array X) (r : X) : 0 ≤ rowCost v r := by
  classical
  unfold rowCost
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => by split <;> simp

theorem triangle_rows (v : Array X) (hs : Symmetric v) :
    triangleSum v = 3 * ∑ r, rowCost v r := by
  let f := fun r a b => max 0 (v r a - v r b)
  have h₁ := tripleSum_rotate f
  have h₂ := tripleSum_rotate (fun r a b => f b r a)
  have h₃ : triangleSum v = tripleSum (fun r a b => f r a b + f b r a + f a b r) := by
    apply tripleSum_congr
    intro r a b _
    unfold f triOsc
    rw [hs b r,hs a r,hs b a]
    simp only [max_def,min_def]
    split_ifs <;> linarith
  rw [tripleSum_add, tripleSum_add] at h₃
  change triangleSum v = 3 * tripleSum f
  linarith

private theorem row_bound (v : Array X) (r a b : X) (ha : r ≠ a) (hb : r ≠ b) :
    ((Fintype.card X - 2 : ℕ) : ℝ) * (v r a - v r b) ≤ rowCost v r := by
  classical
  let w (i j : X) := if Active r i j then max 0 (v r i - v r j) else 0
  have nn (i j : X) : 0 ≤ w i j := by unfold w; split <;> simp
  let s := (univ.erase r).erase a
  have size : s.card = Fintype.card X - 2 := by
    unfold s
    rw [card_erase_of_mem (show a ∈ univ.erase r by simp [ha.symm]),
      card_erase_of_mem (mem_univ _),card_univ]
    omega
  calc
    _ = ∑ _ ∈ s, (v r a - v r b) := by rw [sum_const,size,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, (w a i + w i b) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨ia,ir,_⟩ := show i ≠ a ∧ i ≠ r ∧ i ∈ univ from by simpa [s] using hi
      have e : v r a - v r i ≤ w a i := by
        simp [w,Active,ha,ir.symm,ia.symm]
      have g : v r i - v r b ≤ w i b := by
        by_cases h : i = b
        · subst i; simpa using nn b b
        simp [w,Active,ir.symm,hb,h]
      linarith
    _ ≤ (∑ i, w a i) + ∑ i ∈ univ.erase a, ∑ j, w i j := by
      rw [sum_add_distrib]
      refine add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn _ _)) ?_
      have sub : s ⊆ univ.erase a := by
        intro i hi
        exact mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_univ i⟩
      exact le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn _ _))
        (sum_le_sum (fun i _ => single_le_sum (f:=w i) (fun j _ => nn i j) (mem_univ b)))
    _ = rowCost v r := by
      rw [add_comm, sum_erase_add _ _ (mem_univ a)]
      rfl

private theorem pair_bound [DecidableEq X] (v : Array X) (hs : Symmetric v) (a b c d : X)
    (hab : a ≠ b) (hcd : c ≠ d) :
    ((Fintype.card X - 2 : ℕ) : ℝ) * (v a b - v c d) ≤ ∑ r ∈ ({a,c} : Finset X), rowCost v r := by
  classical
  by_cases h : a = c
  · subst c
    simpa using row_bound v a b d hab hcd
  rw [sum_insert (by simp [h]), sum_singleton]
  have h₁ := row_bound v a b c hab h
  have h₂ := row_bound v c a d (Ne.symm h) hcd
  rw [hs c a] at h₂
  linarith

private theorem endpoints (v : Array X) (hs : Symmetric v) (a b c d : X)
    (hab : a ≠ b) (hcd : c ≠ d) (had : a ≠ d) (hbc : b ≠ c) :
    2 * ((Fintype.card X - 2 : ℕ) : ℝ) * (v a b - v c d) ≤ ∑ r, rowCost v r := by
  classical
  have h₁ := pair_bound v hs a b c d hab hcd
  have h₂ := pair_bound v hs b a d c hab.symm hcd.symm
  rw [hs b a, hs d c] at h₂
  have dis : Disjoint ({a,c} : Finset X) {b,d} := by simp [hab.symm,had.symm,hbc,hcd.symm]
  have sub := sum_le_sum_of_subset_of_nonneg (f:=rowCost v)
    (subset_univ (({a,c} : Finset X) ∪ {b,d})) (fun r _ _ => cost_pos v r)
  rw [sum_union dis] at sub
  linarith

theorem sharp_triangle [DecidableEq X] [Nontrivial X] (v : Array X) (hs : Symmetric v) :
    6 * ((Fintype.card X - 2 : ℕ) : ℝ) * oscillation v ≤ triangleSum v := by
  obtain ⟨⟨⟨a,b⟩,hab⟩,e⟩ := fmax_attained (fun p : Edge X => v p.1.1 p.1.2)
  obtain ⟨⟨⟨c,d⟩,hcd⟩,g⟩ := fmin_attained (fun p : Edge X => v p.1.1 p.1.2)
  change a ≠ b at hab
  change c ≠ d at hcd
  unfold oscillation
  rw [e,g,triangle_rows v hs]
  change 6 * ((Fintype.card X - 2 : ℕ) : ℝ) * (v a b - v c d) ≤ _
  by_cases h : a ≠ d ∧ b ≠ c
  · linarith [endpoints v hs a b c d hab hcd h.1 h.2]
  have ac : a ≠ c := by grind
  have bd : b ≠ d := by grind
  rw [hs c d]
  linarith [endpoints v hs a b d c hab hcd.symm ac bd]

end
end StickyStar
