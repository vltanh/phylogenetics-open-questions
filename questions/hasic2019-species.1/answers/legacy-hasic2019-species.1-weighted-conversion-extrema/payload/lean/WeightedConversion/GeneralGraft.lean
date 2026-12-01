import WeightedConversion.GeneralMarks

namespace WeightedConversion
namespace General

variable {α : Type*} [DecidableEq α]

namespace Context

@[simp] theorem project_fill {S T : Tree α} (K : Context S T) (R : Marked T) :
    (K.fill R).project = K.project R.project := by
  simp only [Marked.project,erase_fill,Cone.Context.fill_project,project]

@[simp] theorem dups_fill {S T : Tree α} (K : Context S T) (R : Marked T) :
    (K.fill R).dups = K.dups + R.dups := by
  simp only [Marked.dups,erase_fill,Cone.Context.fill_dups,dups]

@[simp] theorem losses_fill {S T : Tree α} (K : Context S T) (R : Marked T) :
    (K.fill R).losses = K.losses + R.losses := by
  simp only [Marked.losses,erase_fill,Cone.Context.fill_losses,losses]

/-- An extinct surrounding context has no other observed branch: putting a
single observed subtree in its hole preserves exactly that observed tree. -/
theorem empty_project {S T : Tree α} (K : Context S T)
    (h : K.project none = none) (p : Option (Tree α)) : K.project p = p := by
  induction K with
  | hole S => rfl
  | dupL K Q ih =>
    have hh := (Cone.merge_none_iff (K.project none) Q.project).mp h
    change merge (K.project p) Q.project = p
    rw [ih hh.1,hh.2,Cone.merge_none_right]
  | dupR Q K ih =>
    have hh := (Cone.merge_none_iff Q.project (K.project none)).mp h
    change merge Q.project (K.project p) = p
    rw [hh.1,ih hh.2,Cone.merge_none_left]
  | splitL K Q ih =>
    have hh := (Cone.merge_none_iff (K.project none) Q.project).mp h
    change merge (K.project p) Q.project = p
    rw [ih hh.1,hh.2,Cone.merge_none_right]
  | splitR Q K ih =>
    have hh := (Cone.merge_none_iff Q.project (K.project none)).mp h
    change merge Q.project (K.project p) = p
    rw [hh.1,ih hh.2,Cone.merge_none_left]

end Context

/-- Select an actual marked recipient occurrence, not merely its count. -/
theorem find_marked_loss {S U : Tree α} (R : Marked S) (h : U ∈ R.converted) :
    ∃ K : Context S U, R = K.fill (.loss U true) := by
  induction R with
  | loss S b =>
    cases b with
    | false => simp [Marked.converted] at h
    | true =>
      have he : U = S := by simpa [Marked.converted] using h
      subst U
      exact ⟨.hole S,rfl⟩
  | tip a => simp [Marked.converted] at h
  | dup A B ihA ihB =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases ihA h with ⟨K,rfl⟩
      exact ⟨.dupL K B,rfl⟩
    · rcases ihB h with ⟨K,rfl⟩
      exact ⟨.dupR A K,rfl⟩
  | split A B ihA ihB =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases ihA h with ⟨K,rfl⟩
      exact ⟨.splitL K B,rfl⟩
    · rcases ihB h with ⟨K,rfl⟩
      exact ⟨.splitR A K,rfl⟩

/-- Replacing a marked recipient by an extinct tree preserves the observed
projection and gives exact duplication, loss and mark identities. -/
theorem graft_marked_loss {S U : Tree α} (R : Marked S) (Q : Marked U)
    (hq : Q.project = none) (h : U ∈ R.converted) :
    ∃ R' : Marked S,
      R'.project = R.project ∧ R'.dups = R.dups+Q.dups ∧
      R'.losses+{U} = R.losses+Q.losses ∧
      R'.converted+{U} = R.converted+Q.converted := by
  rcases find_marked_loss R h with ⟨K,rfl⟩
  refine ⟨K.fill Q,?_,?_,?_,?_⟩
  · simp [Context.project_fill,hq,Marked.project,Marked.erase,History.project]
  · simp [Context.dups_fill,Marked.dups,Marked.erase,History.dups]
  · simp [Context.losses_fill,Marked.losses,Marked.erase,History.losses,
      add_assoc,add_comm,add_left_comm]
  · simp [Context.converted_fill,Marked.converted,add_assoc,add_comm,add_left_comm]

/-- The self-descendant case: if the recipient lies inside an extinct child,
put the other child at that recipient and promote the extinct child's context.
This is an actual acyclic graft, even when that child contains duplications. -/
theorem graft_into_dead {S U : Tree α} (R : Marked S) (Q : Marked U)
    (hr : R.project = none) (h : U ∈ R.converted) :
    ∃ R' : Marked S,
      R'.project = Q.project ∧ R'.dups = R.dups+Q.dups ∧
      R'.losses+{U} = R.losses+Q.losses ∧
      R'.converted+{U} = R.converted+Q.converted := by
  rcases find_marked_loss R h with ⟨K,rfl⟩
  have hk : K.project none = none := by
    simpa [Context.project_fill,Marked.project,Marked.erase,History.project] using hr
  refine ⟨K.fill Q,?_,?_,?_,?_⟩
  · exact (Context.project_fill K Q).trans (K.empty_project hk Q.project)
  · simp [Context.dups_fill,Marked.dups,Marked.erase,History.dups]
  · simp [Context.losses_fill,Marked.losses,Marked.erase,History.losses,
      add_assoc,add_comm,add_left_comm]
  · simp [Context.converted_fill,Marked.converted,add_assoc,add_comm,add_left_comm]

/-- Recipient replacement outside a typed hole is disjoint from its filler. -/
theorem Context.graft_marked_loss {S T U : Tree α} (K : Context S T) (Q : Marked U)
    (hq : Q.project = none) (h : U ∈ K.converted) :
    ∃ K' : Context S T,
      K'.project = K.project ∧ K'.dups = K.dups+Q.dups ∧
      K'.losses+{U} = K.losses+Q.losses ∧
      K'.converted+{U} = K.converted+Q.converted := by
  induction K with
  | hole T => simp [Context.converted] at h
  | dupL K B ih =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases ih h with ⟨K',hp,hd,hl,hc⟩
      refine ⟨.dupL K' B,?_,?_,?_,?_⟩
      · funext p; simp [Context.project,Context.erase,Cone.Context.project,hp]
      · simp [Context.dups,Context.erase,Cone.Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,Context.erase,Cone.Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M+B.losses) hl
      · simpa [Context.converted,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M+B.converted) hc
    · rcases General.graft_marked_loss B Q hq h with ⟨B',hp,hd,hl,hc⟩
      refine ⟨.dupL K B',?_,?_,?_,?_⟩
      · funext p; simp [Context.project,Context.erase,Cone.Context.project,hp]
      · simp [Context.dups,Context.erase,Cone.Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,Context.erase,Cone.Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => K.losses+M) hl
      · simpa [Context.converted,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => K.converted+M) hc
  | dupR A K ih =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases General.graft_marked_loss A Q hq h with ⟨A',hp,hd,hl,hc⟩
      refine ⟨.dupR A' K,?_,?_,?_,?_⟩
      · funext p; simp [Context.project,Context.erase,Cone.Context.project,hp]
      · simp [Context.dups,Context.erase,Cone.Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,Context.erase,Cone.Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M+K.losses) hl
      · simpa [Context.converted,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M+K.converted) hc
    · rcases ih h with ⟨K',hp,hd,hl,hc⟩
      refine ⟨.dupR A K',?_,?_,?_,?_⟩
      · funext p; simp [Context.project,Context.erase,Cone.Context.project,hp]
      · simp [Context.dups,Context.erase,Cone.Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,Context.erase,Cone.Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => A.losses+M) hl
      · simpa [Context.converted,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => A.converted+M) hc
  | splitL K B ih =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases ih h with ⟨K',hp,hd,hl,hc⟩
      refine ⟨.splitL K' B,?_,?_,?_,?_⟩
      · funext p; simp [Context.project,Context.erase,Cone.Context.project,hp]
      · simp [Context.dups,Context.erase,Cone.Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,Context.erase,Cone.Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M+B.losses) hl
      · simpa [Context.converted,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M+B.converted) hc
    · rcases General.graft_marked_loss B Q hq h with ⟨B',hp,hd,hl,hc⟩
      refine ⟨.splitL K B',?_,?_,?_,?_⟩
      · funext p; simp [Context.project,Context.erase,Cone.Context.project,hp]
      · simp [Context.dups,Context.erase,Cone.Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,Context.erase,Cone.Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => K.losses+M) hl
      · simpa [Context.converted,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => K.converted+M) hc
  | splitR A K ih =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases General.graft_marked_loss A Q hq h with ⟨A',hp,hd,hl,hc⟩
      refine ⟨.splitR A' K,?_,?_,?_,?_⟩
      · funext p; simp [Context.project,Context.erase,Cone.Context.project,hp]
      · simp [Context.dups,Context.erase,Cone.Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,Context.erase,Cone.Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M+K.losses) hl
      · simpa [Context.converted,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M+K.converted) hc
    · rcases ih h with ⟨K',hp,hd,hl,hc⟩
      refine ⟨.splitR A K',?_,?_,?_,?_⟩
      · funext p; simp [Context.project,Context.erase,Cone.Context.project,hp]
      · simp [Context.dups,Context.erase,Cone.Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,Context.erase,Cone.Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => A.losses+M) hl
      · simpa [Context.converted,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => A.converted+M) hc

end General
end WeightedConversion
