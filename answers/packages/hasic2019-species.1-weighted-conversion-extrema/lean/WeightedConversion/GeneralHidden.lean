import WeightedConversion.GeneralGraft

namespace WeightedConversion
namespace General

variable {α : Type*} [DecidableEq α]

/-- Cancel a hidden duplication and an arbitrary marked same-cell recipient.
All three possible recipient positions are handled by literal typed grafts. -/
theorem cancel_hidden_left {S T : Tree α} (K : Context S T) (E B : Marked T)
    (he : E.project = none) (h : T ∈ (K.fill (.dup E B)).converted) :
    ∃ Q : Marked S,
      Q.project = (K.fill (.dup E B)).project ∧
      Q.dups+{T} = (K.fill (.dup E B)).dups ∧
      Q.losses+{T} = (K.fill (.dup E B)).losses ∧
      Q.converted+{T} = (K.fill (.dup E B)).converted := by
  have hh : T ∈ K.converted ∨ T ∈ E.converted ∨ T ∈ B.converted := by
    simpa [Context.converted_fill,Marked.converted,Multiset.mem_add,or_assoc] using h
  rcases hh with hk | hec | hbc
  · rcases K.graft_marked_loss E he hk with ⟨K',hp,hd,hl,hc⟩
    refine ⟨K'.fill B,?_,?_,?_,?_⟩
    · simp [Context.project_fill,hp,Marked.project,Marked.erase,History.project,he]
    · simp [Context.dups_fill,hd,Marked.dups,Marked.erase,History.dups,
        add_assoc,add_left_comm,add_comm]
    · simpa [Context.losses_fill,Marked.losses,Marked.erase,History.losses,
        add_assoc,add_left_comm,add_comm] using congrArg (fun M => M+B.losses) hl
    · simpa [Context.converted_fill,Marked.converted,add_assoc,add_left_comm,add_comm] using
        congrArg (fun M => M+B.converted) hc
  · rcases graft_into_dead E B he hec with ⟨F,hp,hd,hl,hc⟩
    refine ⟨K.fill F,?_,?_,?_,?_⟩
    · simp [Context.project_fill,hp,Marked.project,Marked.erase,History.project,he]
    · simp [Context.dups_fill,hd,Marked.dups,Marked.erase,History.dups,
        add_assoc,add_left_comm,add_comm]
    · simpa [Context.losses_fill,Marked.losses,Marked.erase,History.losses,
        add_assoc,add_left_comm,add_comm] using congrArg (fun M => K.losses+M) hl
    · simpa [Context.converted_fill,Marked.converted,add_assoc,add_left_comm,add_comm] using
        congrArg (fun M => K.converted+M) hc
  · rcases graft_marked_loss B E he hbc with ⟨F,hp,hd,hl,hc⟩
    refine ⟨K.fill F,?_,?_,?_,?_⟩
    · simp [Context.project_fill,hp,Marked.project,Marked.erase,History.project,he]
    · simp [Context.dups_fill,hd,Marked.dups,Marked.erase,History.dups,
        add_assoc,add_left_comm,add_comm]
    · simpa [Context.losses_fill,Marked.losses,Marked.erase,History.losses,
        add_assoc,add_left_comm,add_comm] using congrArg (fun M => K.losses+M) hl
    · simpa [Context.converted_fill,Marked.converted,add_assoc,add_left_comm,add_comm] using
        congrArg (fun M => K.converted+M) hc

theorem cancel_hidden_right {S T : Tree α} (K : Context S T) (B E : Marked T)
    (he : E.project = none) (h : T ∈ (K.fill (.dup B E)).converted) :
    ∃ Q : Marked S,
      Q.project = (K.fill (.dup B E)).project ∧
      Q.dups+{T} = (K.fill (.dup B E)).dups ∧
      Q.losses+{T} = (K.fill (.dup B E)).losses ∧
      Q.converted+{T} = (K.fill (.dup B E)).converted := by
  have hc : T ∈ (K.fill (.dup E B)).converted := by
    simpa [Context.converted_fill,Marked.converted,add_comm] using h
  rcases cancel_hidden_left K E B he hc with ⟨Q,hp,hd,hl,hc⟩
  refine ⟨Q,?_,?_,?_,?_⟩
  · simpa [Context.project_fill,Marked.project,Marked.erase,History.project,he] using hp
  · simpa [Context.dups_fill,Marked.dups,Marked.erase,History.dups,
      add_assoc,add_left_comm,add_comm] using hd
  · simpa [Context.losses_fill,Marked.losses,Marked.erase,History.losses,add_comm] using hl
  · simpa [Context.converted_fill,Marked.converted,add_comm] using hc

/-- Deleting one donor and one marked recipient at the same species cell
preserves legality of the remaining occurrence matching. -/
theorem cancel_legal {S U : Tree α} (R Q : Marked S) (hr : R.Legal)
    (hd : Q.dups+{U} = R.dups) (hc : Q.converted+{U} = R.converted) : Q.Legal := by
  refine ⟨Multiset.le_iff_count.mpr ?_,Marked.converted_le_losses Q⟩
  intro T
  have h := Multiset.count_le_of_le T hr.1
  change Multiset.count T R.converted ≤ Multiset.count T R.dups at h
  rw [← hd,← hc,Multiset.count_add,Multiset.count_add] at h
  exact Nat.le_of_add_le_add_right h

/-- Exact cost change for paired-hidden cancellation; valid at every weight. -/
theorem cancel_cost {S U : Tree α} (R Q : Marked S)
    (hd : Q.dups+{U} = R.dups) (hl : Q.losses+{U} = R.losses)
    (hc : Q.converted+{U} = R.converted) (d l c : ℝ) :
    Q.cost d l c + c = R.cost d l c := by
  have hD := congrArg Multiset.card hd
  have hL := congrArg Multiset.card hl
  have hC := congrArg Multiset.card hc
  simp only [Multiset.card_add,Multiset.card_singleton] at hD hL hC
  change Q.erase.D+1 = R.erase.D at hD
  change Q.erase.L+1 = R.erase.L at hL
  change Q.C+1 = R.C at hC
  have hdc : Q.erase.D-Q.C = R.erase.D-R.C := by omega
  have hlc : Q.erase.L-Q.C = R.erase.L-R.C := by omega
  have hcr : (R.C : ℝ) = Q.C+1 := by exact_mod_cast hC.symm
  simp only [Marked.cost,hdc,hlc,hcr]
  ring

theorem Context.hidden_mono {S T : Tree α} (K : Context S T) (R : Marked T) :
    R.hiddenDups ≤ (K.fill R).hiddenDups := by
  induction K with
  | hole S => exact le_rfl
  | dupL K Q ih =>
    apply Multiset.le_iff_count.mpr
    intro U
    have h := Multiset.count_le_of_le U (ih R)
    simp only [Context.fill,Marked.hiddenDups,Multiset.count_add]
    omega
  | dupR Q K ih =>
    apply Multiset.le_iff_count.mpr
    intro U
    have h := Multiset.count_le_of_le U (ih R)
    simp only [Context.fill,Marked.hiddenDups,Multiset.count_add]
    omega
  | splitL K Q ih =>
    apply Multiset.le_iff_count.mpr
    intro U
    have h := Multiset.count_le_of_le U (ih R)
    simp only [Context.fill,Marked.hiddenDups,Multiset.count_add]
    omega
  | splitR Q K ih =>
    apply Multiset.le_iff_count.mpr
    intro U
    have h := Multiset.count_le_of_le U (ih R)
    simp only [Context.fill,Marked.hiddenDups,Multiset.count_add]
    omega

/-- Prune an unmarked extinct child. When conversion cells contain no hidden
donor, all removed duplications are unpaired and all removed losses unpaid. -/
theorem prune_unmarked_left {S T : Tree α} (K : Context S T) (E B : Marked T)
    (he : E.live = false) (hc : E.C = 0)
    (hr : (K.fill (.dup E B)).Legal) (hh : (K.fill (.dup E B)).NoHiddenConverted)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) :
    (K.fill B).Legal ∧ (K.fill B).project = (K.fill (.dup E B)).project ∧
    (K.fill B).erase.D < (K.fill (.dup E B)).erase.D ∧
    (K.fill B).cost d l c ≤ (K.fill (.dup E B)).cost d l c := by
  let R := K.fill (.dup E B)
  let Q := K.fill B
  have hep : E.project = none := (Marked.live_false_iff E).mp he
  have hec : E.converted = 0 := Multiset.card_eq_zero.mp hc
  have hconv : Q.converted = R.converted := by
    simp [Q,R,Context.converted_fill,Marked.converted,hec]
  have hdups : Q.dups+({T}+E.dups) = R.dups := by
    simp [Q,R,Context.dups_fill,Marked.dups,Marked.erase,History.dups,
      add_assoc,add_left_comm,add_comm]
  have hloss : Q.losses+E.losses = R.losses := by
    simp [Q,R,Context.losses_fill,Marked.losses,Marked.erase,History.losses,
      add_assoc,add_left_comm,add_comm]
  have hremoved : {T}+E.dups ≤ R.hiddenDups := by
    apply le_trans ?_ (K.hidden_mono (.dup E B))
    simpa [Marked.hiddenDups,he,Marked.hidden_eq_dups_of_dead E he] using
      (Multiset.le_add_right ({T}+E.dups) B.hiddenDups)
  have hlegal : Q.Legal := by
    refine ⟨Multiset.le_iff_count.mpr ?_,Marked.converted_le_losses Q⟩
    intro U
    by_cases hu : U ∈ {T}+E.dups
    · have hz := Multiset.count_eq_zero_of_notMem (hh U (Multiset.mem_of_le hremoved hu))
      rw [hconv,hz]
      exact Nat.zero_le _
    · have hz := Multiset.count_eq_zero_of_notMem hu
      have hb := Multiset.count_le_of_le U hr.1
      change Multiset.count U R.converted ≤ Multiset.count U R.dups at hb
      rw [← hdups,← hconv,Multiset.count_add,hz,add_zero] at hb
      exact hb
  have hD := congrArg Multiset.card hdups
  have hL := congrArg Multiset.card hloss
  have hC := congrArg Multiset.card hconv
  simp only [Multiset.card_add,Multiset.card_singleton] at hD hL
  change Q.erase.D+(1+E.erase.D) = R.erase.D at hD
  change Q.erase.L+E.erase.L = R.erase.L at hL
  change Q.C = R.C at hC
  have hltD : Q.erase.D < R.erase.D := by omega
  refine ⟨hlegal,?_,hltD,?_⟩
  · simp [Q,R,Context.project_fill,Marked.project,Marked.erase,History.project,hep]
  · have hdsub : Q.erase.D-Q.C ≤ R.erase.D-R.C := by omega
    have hlsub : Q.erase.L-Q.C ≤ R.erase.L-R.C := by omega
    have hdt : d * (Q.erase.D-Q.C : ℕ) ≤ d * (R.erase.D-R.C : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hdsub) hd
    have hlt : l * (Q.erase.L-Q.C : ℕ) ≤ l * (R.erase.L-R.C : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hlsub) hl
    change Q.cost d l c ≤ R.cost d l c
    unfold Marked.cost
    simp only [hC] at hdt hlt ⊢
    linarith

theorem prune_unmarked_right {S T : Tree α} (K : Context S T) (B E : Marked T)
    (he : E.live = false) (hc : E.C = 0)
    (hr : (K.fill (.dup B E)).Legal) (hh : (K.fill (.dup B E)).NoHiddenConverted)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) :
    (K.fill B).Legal ∧ (K.fill B).project = (K.fill (.dup B E)).project ∧
    (K.fill B).erase.D < (K.fill (.dup B E)).erase.D ∧
    (K.fill B).cost d l c ≤ (K.fill (.dup B E)).cost d l c := by
  let R := K.fill (.dup B E)
  let Q := K.fill B
  have hep : E.project = none := (Marked.live_false_iff E).mp he
  have hec : E.converted = 0 := Multiset.card_eq_zero.mp hc
  have hconv : Q.converted = R.converted := by
    simp [Q,R,Context.converted_fill,Marked.converted,hec]
  have hdups : Q.dups+({T}+E.dups) = R.dups := by
    simp [Q,R,Context.dups_fill,Marked.dups,Marked.erase,History.dups,
      add_assoc,add_left_comm,add_comm]
  have hloss : Q.losses+E.losses = R.losses := by
    simp [Q,R,Context.losses_fill,Marked.losses,Marked.erase,History.losses,
      add_assoc,add_left_comm,add_comm]
  have hremoved : {T}+E.dups ≤ R.hiddenDups := by
    apply le_trans ?_ (K.hidden_mono (.dup B E))
    simpa [Marked.hiddenDups,he,Marked.hidden_eq_dups_of_dead E he,
      add_assoc,add_left_comm,add_comm] using
      (Multiset.le_add_right ({T}+E.dups) B.hiddenDups)
  have hlegal : Q.Legal := by
    refine ⟨Multiset.le_iff_count.mpr ?_,Marked.converted_le_losses Q⟩
    intro U
    by_cases hu : U ∈ {T}+E.dups
    · have hz := Multiset.count_eq_zero_of_notMem (hh U (Multiset.mem_of_le hremoved hu))
      rw [hconv,hz]
      exact Nat.zero_le _
    · have hz := Multiset.count_eq_zero_of_notMem hu
      have hb := Multiset.count_le_of_le U hr.1
      change Multiset.count U R.converted ≤ Multiset.count U R.dups at hb
      rw [← hdups,← hconv,Multiset.count_add,hz,add_zero] at hb
      exact hb
  have hD := congrArg Multiset.card hdups
  have hL := congrArg Multiset.card hloss
  have hC := congrArg Multiset.card hconv
  simp only [Multiset.card_add,Multiset.card_singleton] at hD hL
  change Q.erase.D+(1+E.erase.D) = R.erase.D at hD
  change Q.erase.L+E.erase.L = R.erase.L at hL
  change Q.C = R.C at hC
  have hltD : Q.erase.D < R.erase.D := by omega
  refine ⟨hlegal,?_,hltD,?_⟩
  · simp [Q,R,Context.project_fill,Marked.project,Marked.erase,History.project,hep]
  · have hdsub : Q.erase.D-Q.C ≤ R.erase.D-R.C := by omega
    have hlsub : Q.erase.L-Q.C ≤ R.erase.L-R.C := by omega
    have hdt : d * (Q.erase.D-Q.C : ℕ) ≤ d * (R.erase.D-R.C : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hdsub) hd
    have hlt : l * (Q.erase.L-Q.C : ℕ) ≤ l * (R.erase.L-R.C : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hlsub) hl
    change Q.cost d l c ≤ R.cost d l c
    unfold Marked.cost
    simp only [hC] at hdt hlt ⊢
    linarith

end General
end WeightedConversion
