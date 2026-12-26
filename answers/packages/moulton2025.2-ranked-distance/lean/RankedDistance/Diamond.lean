module
public import RankedDistance.Isometry
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

theorem markers.le (m : markers C) (p : A ∈ C) (q : B ∈ C) (e : A ⊆ B) :
    A = B := by
  obtain ⟨x,i,z⟩ := m A p
  exact (z B q (e i)).symm

theorem markers.novel (m : markers C) (p : A ∈ C) (q : B ∈ C) (ne : A ≠ B) :
    A ∪ B ∉ C := by
  intro j
  exact ne ((m.le p j subset_union_left).trans (m.le q j subset_union_right).symm)

def bottom3 (C : Cover n) (A B H : Cluster n) :=
  insert (A ∪ B ∪ H) (((C.erase A).erase B).erase H)

theorem roll (m : markers C) (p : A ∈ C) (q : B ∈ C) (h : H ∈ C)
    (e : A ≠ B) (j : B ≠ H) (k : A ≠ H) :
    Step (merge C A B) (bottom3 C A B H) := by
  have f := m.novel p q e
  refine .inl ⟨_,mem_merge.mpr (.inl rfl),H,mem_merge.mpr (.inr ⟨j.symm,k.symm,h⟩),
    fun r => f (r.symm ▸ h),?_⟩
  have y : A ∪ B ∉ (C.erase A).erase B :=
    fun g => f (mem_erase.mp (mem_erase.mp g).2).2
  simp only [merge,bottom3,erase_insert y]

theorem resolve (m : markers C) (p : A ∈ C) (q : B ∈ C) (h : H ∈ C)
    (e : A ≠ B) (j : B ≠ H) (k : A ≠ H) :
    Step (ternary C A B H) (bottom3 C A B H) := by
  have f := m.novel p q e
  have g := m.novel q h j
  have l : A ∪ B ≠ B ∪ H := by
    intro z
    obtain ⟨x,t,v⟩ := m _ p
    have w : x ∈ B ∪ H := z ▸ (show x ∈ A ∪ B from mem_union_left _ t)
    exact (mem_union.mp w).elim (fun a => e (v _ q a).symm) (fun a => k (v _ h a).symm)
  refine .inl ⟨_,mem_insert_self _ _,_,mem_insert_of_mem (mem_insert_self _ _),l,?_⟩
  let S := ((C.erase A).erase B).erase H
  have y : B ∪ H ∉ S := fun i => g (mem_erase.mp (mem_erase.mp (mem_erase.mp i).2).2).2
  have w : A ∪ B ∉ insert (B ∪ H) S := by
    intro i
    rcases mem_insert.mp i with t|t
    · exact l t
    exact f (mem_erase.mp (mem_erase.mp (mem_erase.mp t).2).2).2
  have z : A ∪ B ∪ (B ∪ H) = A ∪ B ∪ H := by ext;simp
  unfold S at w y
  simp only [merge,bottom3,ternary,erase_insert w,erase_insert y,z]

def turn (C D P : Cover n) := Step C D ∧ Step C P ∧ ∃ U, Step D U ∧ Step P U

abbrev moves (C : Cover n) := Relation.ReflTransGen (turn C)

theorem moves.rev (t : moves C D P) : moves C P D := by
  induction t with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨u,v,F,g,h⟩ := e
    exact .head ⟨v,u,F,h,g⟩ ih

theorem by_binary (m : markers C) (s : Step C D) :
    ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ moves C D (merge C A B) := by
  rcases s with ⟨A,a,B,b,e,rfl⟩|⟨A,a,B,b,H,h,e,j,k,rfl⟩
  · exact ⟨A,a,B,b,e,.refl⟩
  exact ⟨A,a,B,b,e,.single ⟨.inr ⟨A,a,B,b,H,h,e,j,k,rfl⟩,.inl ⟨A,a,B,b,e,rfl⟩,_,
    resolve m a b h e j k,roll m a b h e j k⟩⟩

theorem rotate (m : markers C) (p : A ∈ C) (q : B ∈ C) (h : H ∈ C)
    (e : A ≠ B) (k : A ≠ H) : moves C (merge C A B) (merge C A H) := by
  by_cases j : B = H
  · subst H;exact .refl
  have z : bottom3 C A H B = bottom3 C A B H := by
    ext x
    have y : A ∪ H ∪ B = A ∪ B ∪ H := by ac_rfl
    simp only [bottom3,mem_insert,mem_erase,y]
    tauto
  exact .single ⟨.inl ⟨A,p,B,q,e,rfl⟩,.inl ⟨A,p,H,h,k,rfl⟩,_,
    roll m p q h e j k,z ▸ roll m p h q k (Ne.symm j) e⟩

theorem merge_comm (C : Cover n) (A B : Cluster n) : merge C A B = merge C B A := by
  ext x
  rw [mem_merge,mem_merge,union_comm A B]
  tauto

theorem turn_connected (m : markers C) (s : Step C D) (t : Step C P) : moves C D P := by
  obtain ⟨A,a,B,b,e,u⟩ := by_binary m s
  obtain ⟨U,i,V,j,f,v⟩ := by_binary m t
  refine u.trans (Relation.ReflTransGen.trans ?_ (moves.rev v))
  by_cases q : A = U
  · subst U;exact rotate m a b j e f
  refine (rotate m a b i e q).trans ?_
  rw [merge_comm]
  exact rotate m i a j (Ne.symm q) f

end RankedDistance
