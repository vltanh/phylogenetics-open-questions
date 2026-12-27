module
public import BinaryPad.Upper
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

open Letter

variable {a B D m n : ℕ} {l : List Word} {w base : Word}

theorem repeated_length (x : Word) (m : ℕ) : (repeatW x m).length = m*x.length := by
  induction m with
  | zero => simp [repeatW]
  | succ m ih =>
    change (x ++ repeatW x m).length = _
    rw [List.length_append,ih,Nat.succ_mul,add_comm]

theorem window_length (B m n : ℕ) (base w : Word) :
    (window B m n base w).length =
      (2*B+base.length)*(m+1+n) + w.length - base.length := by
  simp only [window,List.length_append,repeated_length,wrap,List.length_replicate]
  apply Nat.eq_sub_of_add_eq
  ring

theorem wrap_sub (a D B : ℕ) (p : base.Sublist w) :
    (wrap B base).Sublist (chunk a D B w) := by
  exact ((p.trans (List.sublist_append_right (tape a D) w)).append_left _).append_right _

theorem repeat_sub (a D B : ℕ) (h : ∀ z ∈ l, base.Sublist z) :
    (repeatW (wrap B base) l.length).Sublist (row a D B l) := by
  induction l with
  | nil => exact List.nil_sublist _
  | cons z l ih =>
    exact (wrap_sub a D B (h z (by simp))).append (ih fun w g => h w (by simp [g]))

theorem skip_words (a D B : ℕ) (l : List Word) :
    (tape a (D*l.length)).Sublist (row a D B l) := by
  induction l with
  | nil => simp [row,tape_zero]
  | cons w l ih =>
    rw [List.length_cons,Nat.mul_succ,add_comm,tape_add]
    have p : (tape a D).Sublist (chunk a D B w) :=
      List.sublist_append_of_sublist_left
        (List.sublist_append_of_sublist_right (List.sublist_append_left _ _))
    exact p.append ih

theorem pack_window (a D B : ℕ) (p q : List Word) (h : ∀ z ∈ p ++ w :: q, base.Sublist z)
    {g : Word} (u : g.Sublist w) :
    (window B p.length q.length base g).Sublist (row a D B (p ++ w :: q)) := by
  have left := repeat_sub (l := p) a D B (base := base) (fun z t => h z (by simp [t]))
  have right := repeat_sub (l := q) a D B (base := base) (fun z t => h z (by simp [t]))
  simpa [window,row] using (left.append (wrap_sub a D B u)).append right

theorem can_pack (a B D P : ℕ) (l : List Word) (base w : Word)
    (good : ∀ z ∈ l, base.Sublist z) (v : fits l w) (m n : ℕ)
    (hm : m < l.length) (hn : n < l.length) :
    ∃ p q, p+q+(m+1+n) = (l++l++l).length ∧
      (tape a (P+D*p) ++ window B m n base w ++ tape a (P+D*q)).Sublist
        (guarded a D B P P (l++l++l)) := by
  obtain ⟨z,h,g⟩ := v
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp h
  let L := l ++ u
  let R := v ++ l
  let b := L.length - m
  have le : m ≤ L.length := by simp [L];omega
  have re : n ≤ R.length := by simp [R];omega
  have eq : l ++ l ++ l =
      L.take b ++ (L.drop b ++ z :: R.take n) ++ R.drop n := by
    calc
      _ = l ++ (u ++ z :: v) ++ l := by rw [← e]
      _ = _ := by
        rw [List.append_assoc (L.take b),List.append_assoc (L.drop b),List.cons_append,
          List.take_append_drop,← List.append_assoc (L.take b),List.take_append_drop]
        simp [L,R]
  have r := congrArg List.length eq
  have c : (L.drop b).length = m := by rw [List.length_drop];unfold b;omega
  have d : (R.take n).length = n := List.length_take_of_le re
  simp only [List.length_append,List.length_cons,c,d] at r
  refine ⟨(L.take b).length,(R.drop n).length,by simp only [List.length_append];omega,?_⟩
  have valid (t : Word) (p : t ∈ L.drop b ++ z :: R.take n) : base.Sublist t := by
    have mem : t ∈ l ++ l ++ l := by rw [eq];exact List.mem_append_left _ (List.mem_append_right _ p)
    exact good t (by simpa using mem)
  have mid := pack_window a D B _ _ valid g
  rw [c,d] at mid
  have left := (skip_words a D B (L.take b)).append_left (tape a P)
  have right := (skip_words a D B (R.drop n)).append_right (tape a P)
  rw [eq,add_comm P (D*(R.drop n).length),tape_add,tape_add]
  simpa only [guarded,row,List.flatMap_append,List.append_assoc] using (left.append mid).append right

end BinaryPad
