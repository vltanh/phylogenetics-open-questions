module
public import CladeTriplets.Reverse
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem only_outer (i : intervals T) (p : a < b) (q : b < c) :
    shape T a b c = 0 ∨ shape T a b c = 1 ∨ shape T a b c = 3 := by
  rcases shape_cases T a b c with h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨U,u,x,y,r⟩ := shape_second.mp h
    exact (r (i _ u _ _ _ x y p.le q.le)).elim
  exact .inr (.inr h)

theorem sweep_agree {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (C D E F : Fin n → Clade n)
    (p : scan T true C) (q : scan S true D)
    (r : scan (reverseTree T) true E) (s : scan (reverseTree S) true F) :
    readout w C D + readout (w ∘ Fin.rev) E F =
      tripleWeight T S w (fun a b => a ≠ 0 ∧ a = b) := by
  rw [scan_count T S w i j _ _ _ _ p q,
    scan_count _ _ _ i.reverse j.reverse _ _ _ _ r s]
  simp only [accepts,ite_true]
  rw [turn_mass]
  simp only [tripleWeight,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases u : a < b
  · by_cases v : b < c
    · rcases only_outer i u v with h|h|h <;> simp [u,v,h,eq_comm]
    simp [v]
  simp [u]

theorem sweep_opp {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (C D G H : Fin n → Clade n)
    (p : scan T true C) (q : scan S true D)
    (r : scan T false G) (s : scan S false H) :
    readout w C C - readout w C H + (readout w D D - readout w D G) =
      tripleWeight T S w (fun a b => a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) := by
  rw [sweep_conflict T S w i j C H p s,sweep_conflict S T w j i D G q r]
  simp only [tripleWeight,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases u : a < b
  · by_cases v : b < c
    · rcases only_outer i u v with h|h|h <;>
        rcases only_outer j u v with k|k|k <;> simp [u,v,h,k]
    simp [v]
  simp [u]

theorem sweep_distance {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (C D E F G H : Fin n → Clade n)
    (p : scan T true C) (q : scan S true D)
    (r : scan (reverseTree T) true E) (s : scan (reverseTree S) true F)
    (g : scan T false G) (h : scan S false H) :
    tripleWeight T S w (fun a b => a ≠ b) =
      (readout w C C + readout (w ∘ Fin.rev) E E) +
      (readout w D D + readout (w ∘ Fin.rev) F F) -
      2*(readout w C D + readout (w ∘ Fin.rev) E F) -
      (readout w C C - readout w C H + (readout w D D - readout w D G)) := by
  rw [distance_split,sweep_agree T T w i i _ _ _ _ p p r r,
    sweep_agree S S w j j _ _ _ _ q q s s,sweep_agree T S w i j _ _ _ _ p q r s,
    sweep_opp T S w i j _ _ _ _ p q g h]
  simp only [tripleWeight,and_true]
  congr!

end CladeTriplets
