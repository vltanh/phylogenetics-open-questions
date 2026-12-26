module
public import CladeTriplets.Sweep
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem append_cut {n : ℕ} (w : Fin n → ℚ) (C : Clade n) (c d : Fin n)
    (adj : d.val = c.val + 1) :
    pairSum w (insert c C) d = pairSum w C c := by
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have e : (x < y ∧ y < d ∧ spanFree (insert c C) x y) ↔
      (x < y ∧ y < c ∧ spanFree C x y) := by
    constructor
    · rintro ⟨p,q,r⟩
      have m : y ≠ c := fun t => r c (mem_insert_self _ _) (t ▸ p) (by omega)
      exact ⟨p,by omega,fun j t => r j (mem_insert_of_mem t)⟩
    rintro ⟨p,q,r⟩
    refine ⟨p,by omega,?_⟩
    intro j t b a
    rcases mem_insert.mp t with u|u
    · exact q.not_ge (u ▸ a)
    exact r j u b a
  simp only [e]

theorem erase_gain {n : ℕ} (w : Fin n → ℚ) (C : Clade n) (j z : Fin n) (h : j ∈ C) :
    pairSum w (C.erase j) z = pairSum w C z + quantity w (blockL C j) * quantity w (blockR C j z) := by
  rw [← atoms,← atoms]
  rw [sum_mul]
  simp only [pairSum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have s : spanFree C x y ↔ spanFree (C.erase j) x y ∧ ¬(x < j ∧ j ≤ y) := by
    refine ⟨fun t => ⟨fun i u => t i (mem_erase.mp u).2,fun a => t j h a.1 a.2⟩,?_⟩
    rintro ⟨u,v⟩ i p q r
    by_cases k : i = j
    · exact v (k ▸ ⟨q,r⟩)
    exact u i (mem_erase.mpr ⟨k,p⟩) q r
  have b : x ∈ blockL C j ∧ y ∈ blockR C j z ↔
      x < j ∧ j ≤ y ∧ y < z ∧ spanFree (C.erase j) x y := by
    simp only [blockL,blockR,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨p,q⟩,a,r,m⟩
      refine ⟨p,a,r,?_⟩
      intro i t l u
      rcases le_or_gt i j with e|e
      · exact q i t l e
      exact m i t e u
    rintro ⟨p,a,r,m⟩
    exact ⟨⟨p,fun i t l u => m i t l (u.trans a)⟩,a,r,fun i t l => m i t (p.trans l)⟩
  have g : atom w (blockL C j) x * atom w (blockR C j z) y =
      if x < j ∧ j ≤ y ∧ y < z ∧ spanFree (C.erase j) x y then w x * w y else 0 := by
    simp only [← b]
    by_cases u : x ∈ blockL C j <;> by_cases v : y ∈ blockR C j z <;> simp [atom,u,v]
  simp only [s,g]
  by_cases i : x < j
  · by_cases v : j ≤ y
    · simp [i,v,i.trans_le v]
    simp [v]
  simp [i]

end CladeTriplets
