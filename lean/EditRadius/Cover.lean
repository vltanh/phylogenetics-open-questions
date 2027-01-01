module

public import EditRadius.Interior

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem describe_script {W X : Word} {A K : Finset ℕ} {r i : ℕ} {l s : List Event}
    (h : Tiling W X A K r l i s) (hw : inside A W) :
    ∃ ss xs, describes W X A K r l i s ss xs := by
  induction s using WellFounded.induction (measure (fun w : List Event => w.length)).wf
      generalizing l i with
  | h s ih =>
    cases s with
    | nil =>
      refine ⟨[],[],le_rfl,by simp,h.iw,?_,by trivial⟩
      simp [inst,part,sl,write]
    | cons e v =>
      have order : (e::v).Pairwise (fun a b => a.pos ≤ b.pos) :=
        (legal_iff.mp h.hs).2.imp (fun h => (Nat.le_add_right _ _).trans h)
      obtain ⟨f,m,s,eq,block,gap⟩ := first_block (3*H r) (x:=Event.pos) order
      have separated : ∀ a ∈ s, f.pos+6*H r < a.pos := by
        intro a ha
        have := gap a ha
        omega
      rw [eq] at h ⊢
      have step : ∃ k, TileStep W X A K r l i m s k := by
        by_cases close : ∃ a ∈ m, boundaryHit W r a
        · exact fixed_step h block separated close
        · exact deep_step h hw block separated (by simpa using close)
      obtain ⟨k,st⟩ := step
      have small : s.length < (e::v).length := by
        rw [eq,List.length_append]
        have := List.length_pos_of_mem block.ends.1
        omega
      obtain ⟨ss,xs,desc⟩ := ih s small st.tail
      exact st.join _ _ desc

/-- **Lemma 25** (`lem:cover`). A shortest script in eligible segments has a description by the enumerated slots. -/
theorem cover_script {W X : Word} {A K : Finset ℕ} {r : ℕ} {s : List Event}
    (hs : legal W.length A 0 s) (hw : inside A W) (size : s.length ≤ r)
    (out : write 0 W s = X) (elig : ∀ e ∈ s, tile W r e ∈ K) :
    ∃ ss ∈ listsOf (slotsOf W r K A) r, ∃ xs, placed W r ∅ 0 ss xs ∧
      inst W 0 ss xs = X ∧ guarded W X A r [] 0 ss xs := by
  have h : Tiling W X A K r [] 0 s :=
    ⟨Nat.zero_le _,by trivial,hs,elig,.inl rfl,by simpa using out.symm,by simpa using size⟩
  obtain ⟨ss,xs,len,hmem,fit,eq,guards⟩ := describe_script h hw
  refine ⟨ss,listsOf_mem.mpr ⟨len.trans size,hmem⟩,xs,fit,?_,?_⟩
  · rw [eq,← out]
    simp [part,sl]
  · simpa [part,sl,write] using guards

end EditRadius
