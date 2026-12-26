module
public import ArityThreshold.Codes
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

theorem transfer_from_data {n k : ℕ} (e f : Fin k ↪ Fin n) (A B : Net k)
    (cross : Prop) (data : PairData e f A B cross) :
    fits Net.AtMostTwo e f A B ∧ (fits Net.LevelOne e f A B ↔ ¬ cross) := by
  obtain ⟨⟨M,m,a,b,free,as⟩,force⟩ := data
  have cap {u : ℕ} (le : width (twoRequests cross) 1 ≤ u) : Capacity M u := by
    obtain ⟨h,p⟩ := (width_iff _ _).mp le
    intro S s
    rw [deg_eq]
    rcases as S s with z|⟨i,f,t,g⟩
    · exact z.trans h
    exact (card_le_card_of_injOn f
      (fun v hv => mem_filter.mpr ⟨mem_univ _,t v hv⟩) g).trans (p i)
  have bound : width (twoRequests cross) 1 ≤ 2 := by
    rw [width_iff]
    exact ⟨by decide,fun i => (card_filter_le _ _).trans (by simp)⟩
  refine ⟨⟨M,m,binary_two (cap bound),a,b⟩,?_,?_⟩
  · rintro ⟨N,h,t,u,v⟩ bad
    obtain ⟨r,g,w,z⟩ := force bad N h u v
    have one := block_bound N h (cap_one t) (twoRequests cross) r g w z
    have low := (width_iff _ _).mpr ⟨le_refl 1,one⟩
    have eq := (local_test _ _ le_rfl).mp low 0 1 ⟨bad,by decide⟩
    exact absurd eq (by decide)
  intro good
  have low := (local_test (twoRequests cross) 1 le_rfl).mpr
    (fun _ _ h => (good h.1).elim)
  refine ⟨M,m,⟨free,?_⟩,a,b⟩
  intro S sz g x hx y hy u v
  have c := cap low S ⟨sz,g⟩
  rw [deg_eq] at c
  exact card_le_one.mp c x (mem_filter.mpr ⟨mem_univ _,hx,u⟩)
    y (mem_filter.mpr ⟨mem_univ _,hy,v⟩)

theorem obstruction_from_data {k : ℕ} (e f : Fin k ↪ Fin (k+1)) (A B : Net k)
    (diff : Set.range e ≠ Set.range f) (ha : A.Binary ∧ A.LevelOne)
    (hb : B.Binary ∧ B.LevelOne) (data : PairData e f A B True) :
    ∃ (e f : Fin k ↪ Fin (k+1)) (A B : Net k),
      Set.range e ≠ Set.range f ∧ A.Binary ∧ A.LevelOne ∧ B.Binary ∧ B.LevelOne ∧
      fits Net.AtMostTwo e f A B ∧ ¬ fits Net.LevelOne e f A B := by
  obtain ⟨high,low⟩ := transfer_from_data e f A B True data
  exact ⟨e,f,A,B,diff,ha.1,ha.2,hb.1,hb.2,high,fun h => low.mp h trivial⟩

end ArityThreshold
