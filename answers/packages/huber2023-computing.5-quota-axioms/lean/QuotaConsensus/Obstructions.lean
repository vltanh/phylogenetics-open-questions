module

public import QuotaConsensus.Extend

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus


namespace Tests
abbrev T := Fin 3
abbrev F := System T

def star : F := {(univ, ∅), ({0}, ∅), ({1}, ∅), ({2}, ∅)}
def x : SP T := ({0,1}, ∅)
def y : SP T := ({1,2}, ∅)
def r : SP T := ({0}, {2})
def s : SP T := ({1}, {2})
def t : SP T := ({0,1}, {2})
def d : SP T := ({0}, {1,2})

def add (f : Bool) (a : SP T) (G : F) := if f then insert a G else G

def ordinary (i j : Bool) : F := add i x (add j y star)
def reticulate (i j k : Bool) : F := add i r (add j s (add k t star))
def dependent (i j : Bool) : F := add i d (add j y star)

local instance (a : SP T) : Decidable (Valid a) := by
  unfold Valid
  infer_instance

local instance (a b : SP T) : Decidable (Below a b) := by
  unfold Below
  infer_instance

local instance (a b : SP T) : Decidable (PairOK a b) := by
  unfold PairOK ExactlyOne
  infer_instance

local instance (a b c : SP T) : Decidable (Forbidden a b c) := by
  unfold Forbidden
  infer_instance

private theorem compatible_of_checked_ballot (F : System T)
    (hv : ∀ a : F, Valid a.val) (hr : (univ, ∅) ∈ F)
    (ht : ∀ x : T, ({x}, ∅) ∈ F)
    (hs : ∀ a : F, a.val.2 ≠ ∅ → stem a.val ∈ F)
    (hp : ∀ a b : F, a.val ≠ b.val → PairOK a.val b.val)
    (hf : ∀ a b c : F, ¬Forbidden a.val b.val c.val) : Compatible F :=
  ⟨fun a ha => hv ⟨a, ha⟩, hr, ht, fun a ha => hs ⟨a, ha⟩,
    fun a ha b hb => hp ⟨a, ha⟩ ⟨b, hb⟩,
    fun a ha b hb c hc => hf ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩⟩

section FiniteWitnesses
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000


theorem ordinary_ok (i j : Bool) (h : ¬(i ∧ j)) : Compatible (ordinary i j) := by
  cases i <;> cases j <;> try exact (h ⟨rfl, rfl⟩).elim
  all_goals apply compatible_of_checked_ballot <;> decide

theorem reticulate_ok (i j k : Bool) (h : ¬(i ∧ j ∧ k)) :
    Compatible (reticulate i j k) := by
  cases i <;> cases j <;> cases k <;> try exact (h ⟨rfl, rfl, rfl⟩).elim
  all_goals apply compatible_of_checked_ballot <;> decide

theorem dependent_ok (i j : Bool) (h : i → j) : Compatible (dependent i j) := by
  cases i <;> cases j <;> try exact (Bool.false_ne_true (h rfl)).elim
  all_goals apply compatible_of_checked_ballot <;> decide

theorem ordinary_mem : ∀ i j, (x ∈ ordinary i j ↔ i) ∧ (y ∈ ordinary i j ↔ j) := by decide

theorem reticulate_mem : ∀ i j k,
    (r ∈ reticulate i j k ↔ i) ∧ (s ∈ reticulate i j k ↔ j) ∧ (t ∈ reticulate i j k ↔ k) := by
  decide

theorem dependent_mem : ∀ i j, (d ∈ dependent i j ↔ i) ∧ (y ∈ dependent i j ↔ j) := by decide

theorem ordinary_bad : ¬ PairOK x y := by decide
theorem reticulate_bad : Forbidden r s t := by decide

end FiniteWitnesses
end Tests

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

omit [Fintype α] in
theorem mem_votes (P : Profile α ι) (a : SP α) (i : ι) :
    i ∈ votes P a ↔ a ∈ P i := by simp [votes]

omit [Fintype ι] in
theorem embed_ballots {β : Type*} [Fintype β] [DecidableEq β] (e : β ↪ α) {P : Profile β ι} (hP : Ballots P) :
    Ballots (fun i => extendBallot e (P i)) :=
  fun i => extend_compatible e (hP i)

theorem embed_supporters {β : Type*} [Fintype β] [DecidableEq β] (e : β ↪ α) {P : Profile β ι} (hP : Ballots P)
    {a : SP β} {A : Finset ι} (ha : ∀ i, a ∈ P i ↔ i ∈ A) :
    votes (fun i => extendBallot e (P i)) (liftPair e a) = A := by
  ext i
  rw [mem_votes, lift_mem e (hP i), ha i]

namespace Tests

omit [DecidableEq α] in
theorem embed (h : 3 ≤ Fintype.card α) : Nonempty (T ↪ α) :=
  Function.Embedding.nonempty_of_card_le (by simpa [T] using h)

theorem ordinary_profile (h : 3 ≤ Fintype.card α) (A B : Finset ι)
    (hd : ¬∃ i, i ∈ A ∧ i ∈ B) :
    ∃ (P : Profile α ι) (a b : SP α), Ballots P ∧ Valid a ∧ Valid b ∧
      kind a = false ∧ kind b = false ∧ votes P a = A ∧ votes P b = B ∧ a ≠ b ∧ ¬PairOK a b := by
  obtain ⟨e⟩ := embed h
  let P (i : ι) := ordinary (decide (i ∈ A)) (decide (i ∈ B))
  have hP : Ballots P := fun i => ordinary_ok _ _ fun h' =>
    hd ⟨i, of_decide_eq_true h'.1, of_decide_eq_true h'.2⟩
  refine ⟨_, liftPair e x, liftPair e y, embed_ballots e hP,
    lift_valid e (by unfold Valid; decide), lift_valid e (by unfold Valid; decide),
    (lift_kind e _).trans (by decide), (lift_kind e _).trans (by decide),
    embed_supporters e hP ?_, embed_supporters e hP ?_,
    fun he => (by decide : x ≠ y) (lift_injective e he), fun he => ordinary_bad ((lift_pair e x y).mp he)⟩
  · exact fun i => (ordinary_mem _ _).1.trans decide_eq_true_iff
  · exact fun i => (ordinary_mem _ _).2.trans decide_eq_true_iff

theorem reticulate_profile (h : 3 ≤ Fintype.card α) (A B C : Finset ι)
    (hd : ¬∃ i, i ∈ A ∧ i ∈ B ∧ i ∈ C) :
    ∃ (P : Profile α ι) (a b c : SP α), Ballots P ∧ Valid a ∧ Valid b ∧ Valid c ∧
      kind a = true ∧ kind b = true ∧ kind c = true ∧ votes P a = A ∧ votes P b = B ∧
      votes P c = C ∧ Forbidden a b c := by
  obtain ⟨e⟩ := embed h
  let P (i : ι) := reticulate (decide (i ∈ A)) (decide (i ∈ B)) (decide (i ∈ C))
  have hP : Ballots P := fun i => reticulate_ok _ _ _ fun h' =>
    hd ⟨i, of_decide_eq_true h'.1, of_decide_eq_true h'.2.1, of_decide_eq_true h'.2.2⟩
  refine ⟨_, liftPair e r, liftPair e s, liftPair e t, embed_ballots e hP,
    lift_valid e (by unfold Valid; decide), lift_valid e (by unfold Valid; decide), lift_valid e (by unfold Valid; decide),
    (lift_kind e _).trans (by decide), (lift_kind e _).trans (by decide),
    (lift_kind e _).trans (by decide), embed_supporters e hP ?_,
    embed_supporters e hP ?_, embed_supporters e hP ?_,
    (lift_forbidden e r s t).mpr reticulate_bad⟩
  · exact fun i => (reticulate_mem _ _ _).1.trans decide_eq_true_iff
  · exact fun i => (reticulate_mem _ _ _).2.1.trans decide_eq_true_iff
  · exact fun i => (reticulate_mem _ _ _).2.2.trans decide_eq_true_iff

theorem dependent_profile (h : 3 ≤ Fintype.card α) (A B : Finset ι) (hab : A ⊆ B) :
    ∃ (P : Profile α ι) (a : SP α), Ballots P ∧ Valid a ∧ kind a = true ∧ votes P a = A ∧
      votes P (stem a) = B := by
  obtain ⟨e⟩ := embed h
  let P (i : ι) := dependent (decide (i ∈ A)) (decide (i ∈ B))
  have hP : Ballots P := fun _ => dependent_ok _ _
    fun hi => decide_eq_true (hab (of_decide_eq_true hi))
  refine ⟨_, liftPair e d, embed_ballots e hP,
    lift_valid e (by unfold Valid; decide), (lift_kind e _).trans (by decide),
    embed_supporters e hP ?_, ?_⟩
  · exact fun i => (dependent_mem _ _).1.trans decide_eq_true_iff
  · have eq : stem (liftPair e d) = liftPair e y := by simp [liftPair, stem, d, y]
    rw [eq]
    exact embed_supporters e hP fun i => (dependent_mem _ _).2.trans decide_eq_true_iff

theorem realise (h : 3 ≤ Fintype.card α) (b : Bool) :
    ∃ a : SP α, Valid a ∧ kind a = b ∧ ∀ A : Finset ι,
      ∃ P : Profile α ι, Ballots P ∧ votes P a = A := by
  obtain ⟨e⟩ := embed h
  have both : ∀ A : Finset ι, ∃ P : Profile α ι, Ballots P ∧ votes P (liftPair e d) = A ∧
      votes P (liftPair e y) = A := by
    intro A
    let P (i : ι) := dependent (decide (i ∈ A)) (decide (i ∈ A))
    have hP : Ballots P := fun _ => dependent_ok _ _ id
    exact ⟨_, embed_ballots e hP, embed_supporters e hP
      (fun _ => (dependent_mem _ _).1.trans decide_eq_true_iff),
      embed_supporters e hP (fun _ => (dependent_mem _ _).2.trans decide_eq_true_iff)⟩
  cases b
  · refine ⟨liftPair e y, lift_valid e (by unfold Valid; decide), (lift_kind e _).trans (by decide), ?_⟩
    intro A
    obtain ⟨P, hp, _, hA⟩ := both A
    exact ⟨P, hp, hA⟩
  · refine ⟨liftPair e d, lift_valid e (by unfold Valid; decide), (lift_kind e _).trans (by decide), ?_⟩
    intro A
    obtain ⟨P, hp, hA, _⟩ := both A
    exact ⟨P, hp, hA⟩

end Tests

end QuotaConsensus
