import WeightedConversion.ConeBasic

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

/-- Replace a literal loss occurrence by an extinct history in the same
species cell. The unchanged projection and both event identities are proved
by recursion on the actual history, not supplied as a rewriting contract. -/
theorem graft_loss {S T : Tree α} (R : History S) (Q : History T)
    (hq : Q.project = none) (h : T ∈ R.losses) :
    ∃ R' : History S,
      R'.project = R.project ∧ R'.dups = R.dups + Q.dups ∧
      R'.losses + {T} = R.losses + Q.losses := by
  induction R with
  | loss S =>
    have ht : T = S := by simpa [History.losses] using h
    subst T
    exact ⟨Q,hq,by simp [History.dups],by simp [History.losses,add_comm]⟩
  | tip a => simp [History.losses] at h
  | dup A B ihA ihB =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases ihA h with ⟨A',hp,hd,hl⟩
      refine ⟨.dup A' B,?_,?_,?_⟩
      · simp [History.project,hp]
      · simp [History.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [History.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M + B.losses) hl
    · rcases ihB h with ⟨B',hp,hd,hl⟩
      refine ⟨.dup A B',?_,?_,?_⟩
      · simp [History.project,hp]
      · simp [History.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [History.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => A.losses + M) hl
  | split A B ihA ihB =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases ihA h with ⟨A',hp,hd,hl⟩
      refine ⟨.split A' B,?_,?_,?_⟩
      · simp [History.project,hp]
      · simp [History.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [History.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M + B.losses) hl
    · rcases ihB h with ⟨B',hp,hd,hl⟩
      refine ⟨.split A B',?_,?_,?_⟩
      · simp [History.project,hp]
      · simp [History.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [History.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => A.losses + M) hl

/-- The same loss replacement in a one-hole context. Because the selected
loss belongs to the context, it is disjoint from whatever fills the hole. -/
theorem Context.graft_loss {S T U : Tree α} (K : Context S T) (Q : History U)
    (hq : Q.project = none) (h : U ∈ K.losses) :
    ∃ K' : Context S T,
      K'.project = K.project ∧ K'.dups = K.dups + Q.dups ∧
      K'.losses + {U} = K.losses + Q.losses := by
  induction K with
  | hole T => simp [Context.losses] at h
  | dupL K B ih =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases ih h with ⟨K',hp,hd,hl⟩
      refine ⟨.dupL K' B,?_,?_,?_⟩
      · funext p; simp [Context.project,hp]
      · simp [Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M + B.losses) hl
    · rcases Cone.graft_loss B Q hq h with ⟨B',hp,hd,hl⟩
      refine ⟨.dupL K B',?_,?_,?_⟩
      · funext p; simp [Context.project,hp]
      · simp [Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => K.losses + M) hl
  | dupR A K ih =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases Cone.graft_loss A Q hq h with ⟨A',hp,hd,hl⟩
      refine ⟨.dupR A' K,?_,?_,?_⟩
      · funext p; simp [Context.project,hp]
      · simp [Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M + K.losses) hl
    · rcases ih h with ⟨K',hp,hd,hl⟩
      refine ⟨.dupR A K',?_,?_,?_⟩
      · funext p; simp [Context.project,hp]
      · simp [Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => A.losses + M) hl
  | splitL K B ih =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases ih h with ⟨K',hp,hd,hl⟩
      refine ⟨.splitL K' B,?_,?_,?_⟩
      · funext p; simp [Context.project,hp]
      · simp [Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M + B.losses) hl
    · rcases Cone.graft_loss B Q hq h with ⟨B',hp,hd,hl⟩
      refine ⟨.splitL K B',?_,?_,?_⟩
      · funext p; simp [Context.project,hp]
      · simp [Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => K.losses + M) hl
  | splitR A K ih =>
    rcases Multiset.mem_add.mp h with h | h
    · rcases Cone.graft_loss A Q hq h with ⟨A',hp,hd,hl⟩
      refine ⟨.splitR A' K,?_,?_,?_⟩
      · funext p; simp [Context.project,hp]
      · simp [Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => M + K.losses) hl
    · rcases ih h with ⟨K',hp,hd,hl⟩
      refine ⟨.splitR A K',?_,?_,?_⟩
      · funext p; simp [Context.project,hp]
      · simp [Context.dups,hd,add_assoc,add_left_comm,add_comm]
      · simpa [Context.losses,add_assoc,add_left_comm,add_comm] using
          congrArg (fun M => A.losses + M) hl

end Cone
end WeightedConversion
