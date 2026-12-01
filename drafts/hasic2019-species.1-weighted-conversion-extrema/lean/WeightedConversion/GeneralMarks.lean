import WeightedConversion.GeneralDefs
import WeightedConversion.ConeFamily

namespace WeightedConversion
namespace General

variable {α : Type*} [DecidableEq α]

namespace Marked

@[simp] theorem erase_mark {S : Tree α} (R : History S) (M : Multiset (Tree α)) :
    (mark R M).erase = R := by
  induction R generalizing M with
  | loss S => rfl
  | tip a => rfl
  | dup R Q ihR ihQ => simp [mark,erase,ihR,ihQ]
  | split R Q ihR ihQ => simp [mark,erase,ihR,ihQ]

/-- Greedy traversal selects exactly the available multiplicity at each cell. -/
theorem count_mark {S : Tree α} (R : History S) (M : Multiset (Tree α)) (U : Tree α) :
    ((mark R M).converted).count U = min (M.count U) (R.losses.count U) := by
  induction R generalizing M with
  | loss S =>
    by_cases hUS : U = S
    · subst U
      by_cases hS : S ∈ M
      · have hp := Multiset.count_pos.mpr hS
        simp [mark,converted,History.losses,hS,Multiset.count_singleton] <;> omega
      · simp [mark,converted,History.losses,hS,Multiset.count_singleton]
    · by_cases hS : S ∈ M <;>
        simp [mark,converted,History.losses,Multiset.count_singleton,hUS,hS]
  | tip a => simp [mark,converted,History.losses]
  | dup R Q ihR ihQ =>
    simp only [mark,converted,History.losses,Multiset.count_add,ihR,ihQ,Multiset.count_sub]
    omega
  | split R Q ihR ihQ =>
    simp only [mark,converted,History.losses,Multiset.count_add,ihR,ihQ,Multiset.count_sub]
    omega

theorem converted_mark {S : Tree α} (R : History S) (M : Multiset (Tree α))
    (h : M ≤ R.losses) : (mark R M).converted = M := by
  apply Multiset.ext'
  intro U
  rw [count_mark]
  exact min_eq_left (Multiset.count_le_of_le U h)

/-- Every original occurrence-count pairing has an explicit recipient marking. -/
theorem mark_pairing {S : Tree α} (R : History S) (P : Pairing R) :
    (mark R P.converted).Legal ∧ (mark R P.converted).converted = P.converted := by
  have hm := converted_mark R P.converted P.le_losses
  exact ⟨by simpa only [Legal,erase_mark,hm] using And.intro P.le_dups P.le_losses,hm⟩

theorem converted_le_losses {S : Tree α} (R : Marked S) : R.converted ≤ R.erase.losses := by
  induction R with
  | loss S b => cases b <;> simp [converted,erase,History.losses]
  | tip a => simp [converted,erase,History.losses]
  | dup R Q ihR ihQ => exact add_le_add ihR ihQ
  | split R Q ihR ihQ => exact add_le_add ihR ihQ

@[simp] theorem pairing_cost {S : Tree α} (R : Marked S) (h : R.Legal) (d l c : ℝ) :
    (R.pairing h).cost d l c = R.cost d l c := by
  rfl

@[simp] theorem mark_cost {S : Tree α} (R : History S) (P : Pairing R) (d l c : ℝ) :
    (mark R P.converted).cost d l c = P.cost d l c := by
  simp only [cost,erase_mark,C,converted_mark R P.converted P.le_losses,
    Pairing.cost,Pairing.C]

theorem live_project {S : Tree α} (R : Marked S) :
    R.live = R.erase.project.isSome := by
  induction R with
  | loss S b => rfl
  | tip a => rfl
  | dup R Q ihR ihQ =>
    cases hp : R.erase.project <;> cases hq : Q.erase.project <;>
      simp_all [live,erase,History.project,merge]
  | split R Q ihR ihQ =>
    cases hp : R.erase.project <;> cases hq : Q.erase.project <;>
      simp_all [live,erase,History.project,merge]

theorem live_false_iff {S : Tree α} (R : Marked S) :
    R.live = false ↔ R.erase.project = none := by
  rw [live_project]
  cases R.erase.project <;> simp

theorem native_hidden_partition {S : Tree α} (R : Marked S) :
    R.erase.dups = R.nativeDups + R.hiddenDups := by
  induction R with
  | loss S b => simp [erase,History.dups,nativeDups,hiddenDups]
  | tip a => simp [erase,History.dups,nativeDups,hiddenDups]
  | dup R Q ihR ihQ =>
    cases hR : R.live <;> cases hQ : Q.live <;>
      simp [erase,History.dups,nativeDups,hiddenDups,ihR,ihQ,
        hR,hQ,add_assoc,add_comm,add_left_comm]
  | split R Q ihR ihQ =>
    simp [erase,History.dups,nativeDups,hiddenDups,ihR,ihQ,
      add_assoc,add_comm,add_left_comm]

theorem native_zero_of_dead {S : Tree α} (R : Marked S) (h : R.live = false) :
    R.nativeDups = 0 := by
  induction R with
  | loss S b => rfl
  | tip a => simp [live] at h
  | dup R Q ihR ihQ =>
    have hh : R.live = false ∧ Q.live = false := by simpa [live] using h
    simp [nativeDups,hh.1,hh.2,ihR hh.1,ihQ hh.2]
  | split R Q ihR ihQ =>
    have hh : R.live = false ∧ Q.live = false := by simpa [live] using h
    simp [nativeDups,ihR hh.1,ihQ hh.2]

theorem hidden_eq_dups_of_dead {S : Tree α} (R : Marked S) (h : R.live = false) :
    R.hiddenDups = R.erase.dups := by
  simpa only [native_zero_of_dead R h,zero_add] using (native_hidden_partition R).symm

/-- Native duplications are distinct branching nodes of the actual observed
projection, with no restriction on hidden events or their locations. -/
theorem native_budget {S : Tree α} (R : Marked S) :
    R.N + Cone.liveBit R.erase.project ≤ Cone.observedSize R.erase.project := by
  have merge_budget (P Q : Option (Tree α)) :
      (if P.isSome && Q.isSome then 1 else 0 : ℕ) + Cone.liveBit (merge P Q) =
        Cone.liveBit P + Cone.liveBit Q := by
    cases P <;> cases Q <;> simp [Cone.liveBit, merge]
  induction R with
  | loss S b => simp [N,nativeDups,erase,History.project,Cone.liveBit,Cone.observedSize]
  | tip a => simp [N,nativeDups,erase,History.project,Cone.liveBit,Cone.observedSize,Tree.size]
  | @dup S R Q ihR ihQ =>
    have hb := merge_budget R.erase.project Q.erase.project
    have hcard : (if R.live && Q.live then {S} else (0 : Multiset (Tree α))).card =
        (if R.live && Q.live then 1 else 0 : ℕ) := by
      cases (R.live && Q.live) <;> simp
    simp only [N, nativeDups, erase, History.project, Multiset.card_add, Cone.observedSize_merge]
      at ihR ihQ ⊢
    rw [hcard, live_project R, live_project Q]
    omega
  | split R Q ihR ihQ =>
    have hb := merge_budget R.erase.project Q.erase.project
    simp only [N, nativeDups, erase, History.project, Multiset.card_add, Cone.observedSize_merge]
      at ihR ihQ ⊢
    omega

/-- In the reduced tree, every converted donor can be chosen native. -/
theorem converted_le_native {S : Tree α} (R : Marked S) (hl : R.Legal)
    (h : R.NoHiddenConverted) : R.converted ≤ R.nativeDups := by
  apply Multiset.le_iff_count.mpr
  intro U
  by_cases hh : U ∈ R.hiddenDups
  · have hc := Multiset.count_eq_zero_of_notMem (h U hh)
    rw [hc]
    exact Nat.zero_le _
  · have hz := Multiset.count_eq_zero_of_notMem hh
    have hb := Multiset.count_le_of_le U hl.1
    rw [native_hidden_partition,Multiset.count_add,hz,add_zero] at hb
    exact hb

/-- Each extinct subtree reserves one marked leaf while its other marked
leaves pay for hidden duplications. Disjoint child subtrees make these
reservations distinct, including inside nested extinct subtrees. -/
theorem protected_charging {S : Tree α} (R : Marked S) (h : R.Protected) :
    R.H + (if R.live then 0 else min 1 R.C) ≤ R.C := by
  induction R with
  | loss S b => cases b <;> simp [H,C,hiddenDups,converted,live]
  | tip a => simp [H,C,hiddenDups,converted,live]
  | dup R Q ihR ihQ =>
    have hr := ihR h.1
    have hq := ihQ h.2.1
    have hpR := h.2.2.1
    have hpQ := h.2.2.2
    cases hlR : R.live <;> cases hlQ : Q.live <;>
      simp [H,C,hiddenDups,converted,live,hlR,hlQ,Multiset.card_add] at * <;> omega
  | split R Q ihR ihQ =>
    have hr := ihR h.1
    have hq := ihQ h.2
    cases hlR : R.live <;> cases hlQ : Q.live <;>
      simp [H,C,hiddenDups,converted,live,hlR,hlQ,Multiset.card_add] at * <;> omega

/-- The all-weight duplication bound once the concrete reductions terminate. -/
theorem reduced_duplication_bound {S : Tree α} (R : Marked S) (hl : R.Legal)
    (hr : R.Reduced) (hp : R.live = true) :
    R.erase.D ≤ 2 * (Cone.observedSize R.erase.project - 1) := by
  have hc : R.C ≤ R.N := Multiset.card_le_card (converted_le_native R hl hr.1)
  have hh : R.H ≤ R.C := by simpa [hp] using protected_charging R hr.2
  have hn := native_budget R
  have hd := congrArg Multiset.card (native_hidden_partition R)
  change R.erase.D = (R.nativeDups + R.hiddenDups).card at hd
  simp only [Multiset.card_add] at hd
  have hlive : Cone.liveBit R.erase.project = 1 := by
    have hb := (live_project R).symm.trans hp
    cases he : R.erase.project <;> simp_all [Cone.liveBit]
  change R.erase.D = R.N + R.H at hd
  rw [hlive] at hn
  omega

end Marked

namespace Context

@[simp] theorem erase_fill {S T : Tree α} (K : Context S T) (R : Marked T) :
    (K.fill R).erase = K.erase.fill R.erase := by
  induction K with
  | hole S => rfl
  | dupL K Q ih => simp [fill,erase,Marked.erase,ih,Cone.Context.fill]
  | dupR Q K ih => simp [fill,erase,Marked.erase,ih,Cone.Context.fill]
  | splitL K Q ih => simp [fill,erase,Marked.erase,ih,Cone.Context.fill]
  | splitR Q K ih => simp [fill,erase,Marked.erase,ih,Cone.Context.fill]

@[simp] theorem converted_fill {S T : Tree α} (K : Context S T) (R : Marked T) :
    (K.fill R).converted = K.converted + R.converted := by
  induction K with
  | hole S => simp [fill,converted]
  | dupL K Q ih => simp [fill,converted,Marked.converted,ih,add_assoc,add_comm,add_left_comm]
  | dupR Q K ih => simp [fill,converted,Marked.converted,ih,add_assoc]
  | splitL K Q ih => simp [fill,converted,Marked.converted,ih,add_assoc,add_comm,add_left_comm]
  | splitR Q K ih => simp [fill,converted,Marked.converted,ih,add_assoc]

end Context

end General
end WeightedConversion
