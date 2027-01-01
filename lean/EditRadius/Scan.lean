module

public import EditRadius.Insertion

@[expose] public noncomputable section

namespace EditRadius

namespace Insertion

open List

theorem scan_size (k : ℕ) (p w t : Word) : (scan k p w t).length ≤ k+1 ∧
    ∀ v ∈ scan k p w t, p.reverse ++ w <+ v ∧ v.length = p.length + w.length + 1 := by
  induction w generalizing k p t with
  | nil =>
    cases t with
    | nil => simp [scan]
    | cons b t =>
      simp only [scan,length_singleton,mem_singleton,forall_eq,append_nil,length_nil,add_zero]
      exact ⟨by omega,by simp,by simp⟩
  | cons a w ih =>
    cases t with
    | nil => simp [scan]
    | cons b t =>
      have ins : p.reverse ++ a::w <+ p.reverse ++ b::a::w :=
        (sublist_cons_self b _).append_left _
      have len : (p.reverse ++ b::a::w).length = p.length+(a::w).length+1 := by
        simp; omega
      rw [scan.eq_def]
      dsimp only
      split
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih k (a::p) t
      cases k with
      | zero => simp [ins,len]
      | succ k =>
        have h := ih k (a::p) (b::t)
        simp only [reverse_cons,append_assoc,singleton_append,length_cons] at h
        refine ⟨by simpa using Nat.succ_le_succ h.1,?_⟩
        intro v hv
        rcases mem_cons.mp hv with rfl|m
        · exact ⟨ins,len⟩
        exact ⟨(h.2 v m).1,by have := (h.2 v m).2; simp only [length_cons]; omega⟩

/-- **Lemma 15** (`lem:insert`). Number of offers at a missing input. -/
theorem candidate_count (cap : Nat) (w t : Word) :
    (candidates cap w t).length ≤ cap - t.length + 1 :=
  (scan_size _ [] w t).1

/-- **Lemma 15** (`lem:insert`). Every child extends the parent by one insertion. -/
theorem candidate_insertion (cap : Nat) (w t v : Word) (hv : v ∈ candidates cap w t) :
    w.Sublist v ∧ v.length = w.length + 1 := by
  simpa using (scan_size (cap-t.length) [] w t).2 _ hv

theorem miss_head {a b : ℕ} {u x : Word} (h : a::u <+ b::x) (m : a ≠ b) : a::u <+ x := by
  rcases sublist_cons_iff.mp h with l|⟨w,e,_⟩
  · exact l
  exact (m (cons.inj e).1).elim

theorem retain (k : ℕ) (p w t x : Word) (hw : w <+ x) (ht : t <+ x)
    (hl : x.length ≤ t.length+k) (m : ¬t <+ w) :
    ∃ v ∈ scan k p w t, v <+ p.reverse ++ x := by
  induction x generalizing k p w t with
  | nil => simp_all
  | cons c x ih =>
    cases t with
    | nil => simp at m
    | cons b t =>
    cases w with
    | nil =>
      have bmem : [b] <+ c::x := singleton_sublist.mpr (ht.mem (by simp))
      exact ⟨_,by rw [scan.eq_def];exact mem_singleton_self _,bmem.append_left _⟩
    | cons a w =>
      by_cases ac : a = c
      · subst c
        have s := cons_sublist_cons.mp hw
        rw [scan.eq_def]
        dsimp only
        split
        next ab =>
          subst b
          have h := ih k (a::p) w t s (cons_sublist_cons.mp ht)
            (by simp at hl;omega) (fun h => m (h.cons_cons _))
          simpa using h
        next ab =>
          have t' := miss_head ht (Ne.symm ab)
          have pos : 0 < k := by have := t'.length_le; simp only [length_cons] at this hl; omega
          cases k with
          | zero => omega
          | succ k =>
            obtain ⟨v,hv,sub⟩ := ih k (a::p) w (b::t) s t' (by simp at hl ⊢;omega)
              (fun h => m (h.cons _))
            exact ⟨v,mem_cons_of_mem _ hv,by simpa using sub⟩
      have w' := miss_head hw ac
      by_cases bc : b = c
      · subst c
        refine ⟨p.reverse ++ b::a::w,?_,(w'.cons_cons _).append_left _⟩
        rw [scan.eq_def];simp only [ite_eq_right ac]
        cases k <;> simp
      obtain ⟨v,hv,sub⟩ := ih k p _ _ w' (miss_head ht bc) (by simp at hl ⊢;omega) m
      exact ⟨v,hv,sub.trans ((sublist_cons_self _ _).append_left _)⟩

/-- **Lemma 15** (`lem:insert`). Every bounded common extension contains an offered child. -/
theorem preserve_witness (cap : Nat) (w t x : Word) (hw : w.Sublist x)
    (ht : t.Sublist x) (hl : x.length ≤ cap) (hm : ¬ t.Sublist w) :
    ∃ v ∈ candidates cap w t, v.Sublist x := by
  simpa [candidates] using retain (cap-t.length) [] w t x hw ht (by omega) hm

end Insertion

end EditRadius
