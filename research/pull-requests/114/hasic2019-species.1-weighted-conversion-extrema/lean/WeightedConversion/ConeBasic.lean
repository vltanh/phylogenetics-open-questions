import WeightedConversion.ConeDefs
import WeightedConversion.Combinatorics

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

theorem Iso.refl (T : Tree α) : Iso T T := by
  induction T with
  | leaf a => exact .leaf a
  | fork A B ihA ihB => exact .fork ihA ihB

theorem Iso.symm {A B : Tree α} (h : Iso A B) : Iso B A := by
  induction h with
  | leaf a => exact .leaf a
  | fork _ _ ihA ihB => exact .fork ihA ihB
  | crossed _ _ ihA ihB => exact .crossed ihB ihA

theorem Iso.trans {A B C : Tree α} (h : Iso A B) (k : Iso B C) : Iso A C := by
  induction h generalizing C with
  | leaf a => cases k; exact .leaf a
  | fork hA hB ihA ihB =>
    cases k with
    | fork kA kB => exact .fork (ihA kA) (ihB kB)
    | crossed kA kB => exact .crossed (ihA kA) (ihB kB)
  | crossed hA hB ihA ihB =>
    cases k with
    | fork kA kB => exact .crossed (ihA kB) (ihB kA)
    | crossed kA kB => exact .fork (ihA kB) (ihB kA)

theorem optionIso_refl (P : Option (Tree α)) : OptionIso P P := by
  cases P with
  | none => trivial
  | some A => exact Iso.refl A

theorem optionIso_symm {P Q : Option (Tree α)} (h : OptionIso P Q) : OptionIso Q P := by
  cases P <;> cases Q <;> simp_all [OptionIso]
  exact Iso.symm h

theorem optionIso_trans {P Q R : Option (Tree α)}
    (h : OptionIso P Q) (k : OptionIso Q R) : OptionIso P R := by
  cases P <;> cases Q <;> cases R <;> simp_all [OptionIso]
  exact Iso.trans h k

theorem merge_congr {P Q R T : Option (Tree α)}
    (h : OptionIso P Q) (k : OptionIso R T) :
    OptionIso (merge P R) (merge Q T) := by
  cases P <;> cases Q <;> cases R <;> cases T <;> simp_all [OptionIso, merge]
  exact Iso.fork h k

theorem merge_swap (P Q : Option (Tree α)) : OptionIso (merge P Q) (merge Q P) := by
  cases P with
  | none => simpa [merge] using optionIso_refl Q
  | some A =>
    cases Q with
    | none => exact Iso.refl A
    | some B => exact Iso.crossed (Iso.refl A) (Iso.refl B)

@[simp] theorem merge_none_iff (P Q : Option (Tree α)) :
    merge P Q = none ↔ P = none ∧ Q = none := by
  cases P <;> cases Q <;> simp [merge]

@[simp] theorem merge_none_right (P : Option (Tree α)) : merge P none = P := by
  cases P <;> rfl

@[simp] theorem merge_none_left (P : Option (Tree α)) : merge none P = P := rfl

namespace Context

@[simp] theorem fill_dups {S T : Tree α} (K : Context S T) (R : History T) :
    (K.fill R).dups = K.dups + R.dups := by
  induction K with
  | hole => simp [fill, dups]
  | dupL K Q ih => simp [fill, dups, History.dups, ih, add_assoc, add_left_comm, add_comm]
  | dupR Q K ih => simp [fill, dups, History.dups, ih, add_assoc, add_left_comm, add_comm]
  | splitL K Q ih => simp [fill, dups, History.dups, ih, add_assoc, add_left_comm, add_comm]
  | splitR Q K ih => simp [fill, dups, History.dups, ih, add_assoc, add_left_comm, add_comm]

@[simp] theorem fill_losses {S T : Tree α} (K : Context S T) (R : History T) :
    (K.fill R).losses = K.losses + R.losses := by
  induction K with
  | hole => simp [fill, losses]
  | dupL K Q ih => simp [fill, losses, History.losses, ih, add_assoc, add_left_comm, add_comm]
  | dupR Q K ih => simp [fill, losses, History.losses, ih, add_assoc, add_left_comm, add_comm]
  | splitL K Q ih => simp [fill, losses, History.losses, ih, add_assoc, add_left_comm, add_comm]
  | splitR Q K ih => simp [fill, losses, History.losses, ih, add_assoc, add_left_comm, add_comm]

@[simp] theorem fill_project {S T : Tree α} (K : Context S T) (R : History T) :
    (K.fill R).project = K.project R.project := by
  induction K with
  | hole => rfl
  | dupL K Q ih => simp [fill, project, History.project, ih]
  | dupR Q K ih => simp [fill, project, History.project, ih]
  | splitL K Q ih => simp [fill, project, History.project, ih]
  | splitR Q K ih => simp [fill, project, History.project, ih]

theorem project_congr {S T : Tree α} (K : Context S T)
    {P Q : Option (Tree α)} (h : OptionIso P Q) :
    OptionIso (K.project P) (K.project Q) := by
  induction K with
  | hole => exact h
  | dupL K R ih => exact merge_congr ih (optionIso_refl R.project)
  | dupR R K ih => exact merge_congr (optionIso_refl R.project) ih
  | splitL K R ih => exact merge_congr ih (optionIso_refl R.project)
  | splitR R K ih => exact merge_congr (optionIso_refl R.project) ih

theorem converted_loss_outside {S T U : Tree α} (K : Context S T) (R : History T)
    (P : Pairing (K.fill R)) (h : U ∈ P.converted) (hr : U ∉ R.losses) :
    U ∈ K.losses := by
  have hl := Multiset.mem_of_le P.le_losses h
  rw [fill_losses] at hl
  exact (Multiset.mem_add.mp hl).resolve_right hr

end Context

@[simp] theorem mass_loss (S : Tree α) : mass (.loss S) = 0 := by
  simp [mass, History.dups]

@[simp] theorem mass_tip (a : α) : mass (.tip a) = 0 := by
  simp [mass, History.dups]

@[simp] theorem mass_dup {S : Tree α} (R Q : History S) :
    mass (.dup R Q) = S.size + mass R + mass Q := by
  simp [mass, History.dups, Multiset.map_add, Multiset.sum_add, add_assoc]

@[simp] theorem mass_split {A B : Tree α} (R : History A) (Q : History B) :
    mass (.split R Q) = mass R + mass Q := by
  simp [mass, History.dups, Multiset.map_add, Multiset.sum_add]

theorem fill_mass {S T : Tree α} (K : Context S T) (R : History T) :
    mass (K.fill R) = (K.dups.map Tree.size).sum + mass R := by
  simp [mass, Multiset.map_add, Multiset.sum_add]

theorem losses_size_le {S : Tree α} (R : History S) {T : Tree α}
    (h : T ∈ R.losses) : T.size ≤ S.size := by
  induction R with
  | loss S =>
    have ht : T = S := by simpa [History.losses] using h
    subst T
    exact le_rfl
  | tip a => simp [History.losses] at h
  | dup R Q ihR ihQ =>
    rcases Multiset.mem_add.mp h with h | h
    · exact ihR h
    · exact ihQ h
  | split R Q ihR ihQ =>
    rcases Multiset.mem_add.mp h with h | h
    · exact le_trans (ihR h) (Nat.le_add_right _ _)
    · exact le_trans (ihQ h) (Nat.le_add_left _ _)

theorem split_no_root_loss {A B : Tree α} (R : History A) (Q : History B) :
    Tree.fork A B ∉ (History.split R Q).losses := by
  intro h
  have hA := size_pos A
  have hB := size_pos B
  rcases Multiset.mem_add.mp h with h | h
  · have hn := losses_size_le R h
    simp only [Tree.size] at hn
    omega
  · have hn := losses_size_le Q h
    simp only [Tree.size] at hn
    omega

theorem normal_none_dups {S : Tree α} (R : History S)
    (h : Normal R) (hp : R.project = none) : R.dups = 0 := by
  induction R with
  | loss S => rfl
  | tip a => simp [History.project] at hp
  | dup R Q ihR ihQ =>
    have hn := (merge_none_iff R.project Q.project).mp hp
    exact False.elim (h.2.2.1 hn.1)
  | split R Q ihR ihQ =>
    have hn := (merge_none_iff R.project Q.project).mp hp
    simp only [History.dups, ihR h.1 hn.1, ihQ h.2 hn.2, add_zero]

theorem normal_live_no_root_loss {S : Tree α} (R : History S)
    (h : Normal R) (hp : R.project ≠ none) : S ∉ R.losses := by
  induction R with
  | loss S => exact False.elim (hp rfl)
  | tip a => simp [History.losses]
  | dup R Q ihR ihQ =>
    simp only [History.losses, Multiset.mem_add, not_or]
    exact ⟨ihR h.1 h.2.2.1, ihQ h.2.1 h.2.2.2.1⟩
  | split R Q ihR ihQ => exact split_no_root_loss R Q

/-- A normal lost subtree with a loss at its own root cell is that single
loss. This is the self-pair case of hidden-duplication removal. -/
theorem normal_dead_root_loss {S : Tree α} (R : History S)
    (h : Normal R) (hp : R.project = none) (hl : S ∈ R.losses) : R = .loss S := by
  cases R with
  | loss S => rfl
  | tip a => simp [History.project] at hp
  | dup R Q =>
    have hn := (merge_none_iff R.project Q.project).mp hp
    exact False.elim (h.2.2.1 hn.1)
  | split R Q => exact False.elim (split_no_root_loss R Q hl)

end Cone
end WeightedConversion
