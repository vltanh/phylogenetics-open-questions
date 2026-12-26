module
public import BinaryPad.Budget
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

open Letter

variable {a B D P Q : ℕ} {x y w : Word} {l : List Word}

theorem bits (h : x.Sublist (tape a P)) : Bits x := by
  intro c m
  rcases tape_mem (h.subset m) with rfl|rfl <;> rfl

theorem bit_filter (a m : ℕ) : (tape a m).filter binary = tape a m :=
  List.filter_eq_self.mpr (bits (List.Sublist.refl _))

theorem data_filter (a m : ℕ) : (tape a m).filter data = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro c h
  rcases tape_mem h with rfl|rfl <;> decide

theorem clean_filter (h : Clean w) : w.filter binary = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro c m
  have p := h c m
  cases c <;> first | contradiction | decide

theorem chunk_bits (a D B : ℕ) (h : Clean w) :
    (chunk a D B w).filter binary = tape a D := by
  simp [chunk,bit_filter,clean_filter h,binary]

theorem chunk_data (a D B : ℕ) (h : Clean w) :
    (chunk a D B w).filter data = w := by
  simp [chunk,data_filter,List.filter_eq_self.mpr h,data]

theorem row_bits (a D B : ℕ) (h : ∀ w ∈ l, Clean w) :
    (row a D B l).filter binary = tape a (D*l.length) := by
  induction l with
  | nil => simp [row,tape_zero]
  | cons w t ih =>
    change (chunk a D B w ++ row a D B t).filter binary = _
    rw [List.filter_append, chunk_bits _ _ _ (h w (by simp)),ih (by simp_all),
      List.length_cons,mul_add,mul_one,add_comm,tape_add]

theorem guard_filter (a D B P Q : ℕ) (h : ∀ w ∈ l, Clean w) :
    (guarded a D B P Q l).filter binary = tape a (P+D*l.length+Q) := by
  simp only [guarded,List.filter_append,bit_filter,row_bits _ _ _ h,tape_add]

theorem split_chunks {c : Letter} (e : x ++ c :: y = row a D B l) :
    ∃ r w s p q, l = r ++ w :: s ∧ chunk a D B w = p ++ c :: q ∧
      x = row a D B r ++ p ∧ y = q ++ row a D B s := by
  induction l generalizing x with
  | nil => simp [row] at e
  | cons w t ih =>
    change x ++ c :: y = chunk a D B w ++ row a D B t at e
    rcases split_at e with ⟨b,u,v⟩|⟨i,u,v⟩
    · exact ⟨[],w,t,x,b,rfl,u,rfl,v⟩
    obtain ⟨r,z,s,p,q,rfl,h,rfl,rfl⟩ := ih v.symm
    exact ⟨w::r,z,s,p,q,rfl,h,by simp [u,row],rfl⟩

theorem locate {c : Letter} (ne : binary c = false)
    (h : (x ++ c :: y).Sublist (guarded a D B P Q l)) :
    ∃ r w s p q, l = r ++ w :: s ∧ chunk a D B w = p ++ c :: q ∧
      x.Sublist (tape a P ++ row a D B r ++ p) ∧
      y.Sublist (q ++ row a D B s ++ tape a Q) := by
  obtain ⟨z,u,e,hz,hu⟩ := split_match h
  unfold guarded at e
  rcases split_at e.symm with ⟨b,g,rfl⟩|⟨b,_,g⟩
  · rcases split_at g.symm with ⟨v,i,_⟩|⟨v,rfl,i⟩
    · have hc := bits (List.Sublist.refl (tape a P)) c (by rw [i];simp)
      simp [ne] at hc
    obtain ⟨r,w,s,p,q,rfl,j,rfl,rfl⟩ := split_chunks i.symm
    exact ⟨r,w,s,p,q,rfl,j,by simpa using hz,hu⟩
  have hc := bits (List.Sublist.refl (tape a Q)) c (by rw [g];simp)
  simp [ne] at hc

theorem before_left (h : Clean w) (e : chunk a D B w = x ++ left :: y) :
    x.filter binary = [] := by
  have n : left ∉ tape a D ++ w ++ List.replicate B right := by
    have u : left ∉ tape a D := fun z => by have := tape_mem z;simp at this
    have v : left ∉ w := fun z => by have := h _ z;contradiction
    simp [u,v]
  unfold chunk at e
  rw [List.append_assoc (List.replicate B left)] at e
  rcases split_at e.symm with ⟨b,g,_⟩|⟨b,_,g⟩
  · have sub : x.Sublist (List.replicate B left) := by rw [g];exact List.sublist_append_left _ _
    obtain ⟨m,_,rfl⟩ := List.sublist_replicate_iff.mp sub
    simp [binary]
  exact False.elim (n (by rw [g];simp))

theorem after_right (h : Clean w) (e : chunk a D B w = x ++ right :: y) :
    ∀ c ∈ y, c = right := by
  have u : right ∉ tape a D := fun z => by have := tape_mem z;simp at this
  have v : right ∉ w := fun z => by have := h _ z;contradiction
  unfold chunk at e
  rcases split_at e.symm with ⟨b,g,_⟩|⟨b,_,g⟩
  · have z : right ∈ List.replicate B left ++ (tape a D ++ w) := by rw [g];simp
    simp [u,v] at z
  intro c m
  exact (List.mem_replicate.mp (show c ∈ List.replicate B right by rw [g];simp [m])).2

end BinaryPad
