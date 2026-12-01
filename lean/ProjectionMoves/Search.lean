module
public import ProjectionMoves.Local
public section
namespace ProjectionMoves

/-- Assuming every still-unassigned position is scheduled, the pruned recursion
returns exactly the masks admitted by the Horn constraints and the fixed bits. -/
theorem enumerate_iff {I} [DecidableEq I] (ban : I → Prop) (imp clashes : I → I → Prop)
    (todo : List I) (pos neg m : Finset I)
    (cover : ∀ i, i ∈ todo ∨ i ∈ pos ∨ i ∈ neg) :
    m ∈ enumerate ban imp clashes todo pos neg ↔
      model ban imp clashes (· ∈ m) ∧ agrees (· ∈ pos) (· ∈ neg) (· ∈ m) := by
  classical
  induction todo generalizing pos neg with
  | nil =>
    rw [enumerate]
    split
    · rename_i yes
      obtain ⟨w,valid,hp,hn⟩ := yes
      have eq : w=(fun i => i ∈ pos) := by
        funext i
        apply propext
        constructor
        · intro hi
          rcases cover i with h | h | h
          · simp at h
          · exact h
          · exact False.elim (hn i h hi)
        · exact hp i
      subst w
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨valid,hp,hn⟩
      · rintro ⟨_,yes,no⟩
        ext i
        constructor
        · intro im
          rcases cover i with h | h | h
          · simp at h
          · exact h
          · exact False.elim (no i h im)
        · exact yes i
    · rename_i bad
      simp only [List.not_mem_nil,false_iff]
      intro h; exact bad ⟨(·∈m),h⟩
  | cons i xs ih =>
    have left : ∀ j, j ∈ xs ∨ j ∈ insert i pos ∨ j ∈ neg := by
      intro j; have h := cover j
      simp only [List.mem_cons,Finset.mem_insert] at h ⊢
      tauto
    have right : ∀ j, j ∈ xs ∨ j ∈ pos ∨ j ∈ insert i neg := by
      intro j; have h := cover j
      simp only [List.mem_cons,Finset.mem_insert] at h ⊢
      tauto
    rw [enumerate]
    split
    · rw [List.mem_append,ih _ _ left,ih _ _ right]
      unfold agrees
      simp only [Finset.mem_insert]
      constructor
      · rintro (⟨model,yes,no⟩ | ⟨model,yes,no⟩)
        · exact ⟨model,fun j h => yes j (Or.inr h),no⟩
        · exact ⟨model,yes,fun j h => no j (Or.inr h)⟩
      · rintro ⟨model,yes,no⟩
        by_cases b : i∈m
        · refine Or.inl ⟨model,?_,no⟩
          rintro j (rfl | h)
          · exact b
          · exact yes j h
        · refine Or.inr ⟨model,yes,?_⟩
          rintro j (rfl | h)
          · exact b
          · exact no j h
    · rename_i bad
      simp only [List.not_mem_nil,false_iff]
      intro h; exact bad ⟨(·∈m),h⟩

/-- With T complete models and k decisions, at most (k+1)T viable prefixes
occur. Testing both children also charges failed extension tests. -/
theorem prefix_bound (solutions : Finset (List Bool)) (k : ℕ) :
    (prefixSet solutions k).card ≤ solutions.card*(k+1) := by
  classical
  apply Finset.card_biUnion_le_card_mul
  intro w _
  exact (Finset.card_image_le).trans (by simp)

/-- At zero width all positions must advance together. -/
theorem diagonal_moves {I} [Nonempty I] (L t : ℕ) (inside : t<L) (m : Mask I) :
    edge (fun _ : I => L) (fun _ _ a b => a=b) (fun _ => t) m ↔ ∀ i, m i=true := by
  constructor
  · rintro ⟨⟨i,yes⟩,_,same⟩ j
    have h := same i j
    cases hj : m j <;> simp [bump,yes,hj] at h ⊢
  · intro all
    exact ⟨⟨Classical.arbitrary I,all _⟩,fun i => by simp [bump,all]; omega,
      fun i j => by simp [bump,all]⟩

end ProjectionMoves
