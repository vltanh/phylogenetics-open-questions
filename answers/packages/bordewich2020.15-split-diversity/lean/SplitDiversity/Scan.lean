module
public import SplitDiversity.Defs
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {n m t : ℕ}

theorem anchored_hits (B : Sides n m) (a : Fin n) (Y : Finset (Fin n)) (ha : a ∈ Y) (i : Fin m) :
    Hit B Y i ↔ (Y ∩ away B a i).Nonempty := by
  by_cases h : a ∈ B i
  · have m : (Y ∩ B i).Nonempty := ⟨a,mem_inter.mpr ⟨ha,h⟩⟩
    rw [Hit,and_iff_right m]
    simp [away,h,Finset.Nonempty]
  have m : (Y \ B i).Nonempty := ⟨a,mem_sdiff.mpr ⟨ha,h⟩⟩
  simp [Hit,m,away,h]

theorem before_hit {A Y : Finset ℕ} {i : ℕ} (h : Interval A) (p : 0 ∉ A)
    (b : ∀ y ∈ Y, y ≤ i) (j : i+1 ∈ A) :
    (¬(Y ∩ A).Nonempty) ↔ (∀ l ∈ A, Y.sup id < l) := by
  constructor
  · intro e l m
    apply (Finset.sup_lt_iff (show (⊥ : ℕ) < l from Nat.pos_of_ne_zero (by rintro rfl;contradiction))).mpr
    intro y k
    change y < l
    by_contra! lt
    exact e ⟨y,mem_inter.mpr ⟨k,h _ m _ j _ lt ((b _ k).trans (Nat.le_succ _))⟩⟩
  rintro g ⟨x,m⟩
  obtain ⟨a,c⟩ := mem_inter.mp m
  exact (g _ c).not_ge (le_sup (f:=id) a)

theorem stays {A Y : Finset ℕ} {i : ℕ} (b : ∀ y ∈ Y, y ≤ i) (m : (Y ∩ A).Nonempty)
    (z : ¬ Interval A) (p : ∃ u ∈ A, i < u) : Live A i := by
  obtain ⟨x,e⟩ := m
  obtain ⟨u,v⟩ := mem_inter.mp e
  exact ⟨z,⟨x,v,b _ u⟩,p⟩

theorem charge_next (A : Fin m → Finset ℕ) (w : Fin m → ℚ) (valid : permitted A)
    (Y : Finset ℕ) (i : ℕ) (pre : ∀ y ∈ Y, y ≤ i) :
    covered A w (insert (i+1) Y) = covered A w Y + gain A w (Y.sup id) (i+1) (memory A i Y) := by
  unfold covered gain
  rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro s _
  have hit : (insert (i+1) Y ∩ A s).Nonempty ↔ (Y ∩ A s).Nonempty ∨ i+1 ∈ A s := by
    simp only [Finset.Nonempty,mem_inter,mem_insert]
    grind
  by_cases j : i+1 ∈ A s
  · have e : (if Interval (A s) then ∀ l ∈ A s, Y.sup id < l else s ∉ memory A i Y) ↔
        ¬(Y ∩ A s).Nonempty := by
      split
      next ok => exact (before_hit ok (valid s) pre j).symm
      next no =>
        simp only [memory,mem_filter,mem_univ,true_and]
        exact not_congr ⟨And.right,fun e => ⟨stays pre e no ⟨_,j,Nat.lt_succ_self _⟩,e⟩⟩
    by_cases p : (Y ∩ A s).Nonempty <;> simp only [hit,e,p,j] <;> simp
  simp [j]

theorem retain_old (A : Fin m → Finset ℕ) (Y : Finset ℕ) (i : ℕ)
    (pre : ∀ y ∈ Y, y ≤ i) (s) (q : Live (A s) (i+1)) :
    s ∈ memory A i Y ↔ (Y ∩ A s).Nonempty := by
  obtain ⟨u,m,lt⟩ := q.2.2
  simp only [memory,mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun h => ⟨stays pre h q.1 ⟨u,m,by omega⟩,h⟩⟩

theorem project_skip (A : Fin m → Finset ℕ) (Y : Finset ℕ) (i : ℕ)
    (pre : ∀ y ∈ Y, y ≤ i) :
    memory A (i+1) Y = (memory A i Y).filter (fun s => Live (A s) (i+1)) := by
  ext s
  rw [mem_filter]
  by_cases q : Live (A s) (i+1)
  · rw [retain_old A Y i pre s q];simp [memory,q]
  simp [memory,q]

theorem project_take (A : Fin m → Finset ℕ) (Y : Finset ℕ) (i : ℕ)
    (pre : ∀ y ∈ Y, y ≤ i) :
    memory A (i+1) (insert (i+1) Y) =
      ((memory A i Y) ∪ univ.filter (fun s => i+1 ∈ A s)).filter (fun s => Live (A s) (i+1)) := by
  ext s
  rw [mem_filter,mem_union]
  by_cases q : Live (A s) (i+1)
  · rw [retain_old A Y i pre s q]
    simp only [memory,mem_filter,mem_univ,q,Finset.Nonempty,mem_inter,mem_insert]
    grind
  simp [memory,q]

end SplitDiversity
