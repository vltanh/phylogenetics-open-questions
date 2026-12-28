module

public import QuotaConsensus.Coalition

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


namespace PairTest
abbrev T := Fin 2
def r : SP T := ({0}, {1})
def s : SP T := ({1}, {0})
def ballot (i j : Bool) : System T :=
  let F : System T := {(univ, ∅), ({0}, ∅), ({1}, ∅)}
  let G := if i then insert r F else F
  if j then insert s G else G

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



theorem ballot_ok (i j : Bool) (h : ¬(i ∧ j)) : Compatible (ballot i j) := by
  cases i <;> cases j <;> try exact (h ⟨rfl, rfl⟩).elim
  all_goals apply compatible_of_checked_ballot <;> decide

theorem ballot_mem : ∀ i j, (r ∈ ballot i j ↔ i) ∧ (s ∈ ballot i j ↔ j) := by decide
theorem ballot_bad : ¬PairOK r s := by decide
end FiniteWitnesses

omit [DecidableEq α] in
theorem embed (size : Fintype.card α = 2) : Nonempty (T ↪ α) :=
  Function.Embedding.nonempty_of_card_le (by simp [T, size])

theorem witness (size : Fintype.card α = 2) (A B : Finset ι)
    (hd : ¬∃ i, i ∈ A ∧ i ∈ B) :
    ∃ (P : Profile α ι) (a b : SP α), Ballots P ∧ Valid a ∧ Valid b ∧
      kind a = true ∧ kind b = true ∧ votes P a = A ∧ votes P b = B ∧ a ≠ b ∧ ¬PairOK a b := by
  obtain ⟨e⟩ := embed size
  let P (i : ι) := ballot (decide (i ∈ A)) (decide (i ∈ B))
  have hP : Ballots P := fun i => ballot_ok _ _ fun h' =>
    hd ⟨i, of_decide_eq_true h'.1, of_decide_eq_true h'.2⟩
  refine ⟨_, liftPair e r, liftPair e s, embed_ballots e hP,
    lift_valid e (by unfold Valid; decide), lift_valid e (by unfold Valid; decide),
    (lift_kind e _).trans (by decide), (lift_kind e _).trans (by decide),
    embed_supporters e hP ?_, embed_supporters e hP ?_,
    fun he => (by decide : r ≠ s) (lift_injective e he), fun he => ballot_bad ((lift_pair e r s).mp he)⟩
  · exact fun i => (ballot_mem _ _).1.trans decide_eq_true_iff
  · exact fun i => (ballot_mem _ _).2.trans decide_eq_true_iff

end PairTest

theorem compulsory (size : Fintype.card α ≤ 2) {F : System α} (hf : Compatible F)
    {a : SP α} (va : Valid a) (hn : a.2 = ∅) : a ∈ F := by
  have lower := card_pos.mpr va.1
  have upper := card_le_univ a.1
  by_cases h : a.1.card = 1
  · obtain ⟨x, hx⟩ := card_eq_one.mp h
    rw [show a = ({x}, ∅) from Prod.ext hx hn]
    exact hf.tips x
  · rw [show a = (univ, ∅) from Prod.ext (eq_univ_of_card _ (by omega)) hn]
    exact hf.root

omit [Fintype ι] in
theorem singleton_rule (size : Fintype.card α = 1) (R : Rule α ι)
    (safe : ∀ P, Ballots P → Compatible (R P)) [Nonempty ι] : Strict R := by
  have none (a : SP α) (ha : Valid a) : a.2 = ∅ := by
    have hu := card_le_univ (a.1 ∪ a.2)
    rw [card_union_of_disjoint ha.2] at hu
    have pos := card_pos.mpr ha.1
    exact card_eq_zero.mp (by omega)
  intro P hp a
  obtain ⟨i⟩ := ‹Nonempty ι›
  constructor
  · intro ha j
    have v := (safe P hp).valid _ ha
    exact compulsory (by omega) (hp j) v (none a v)
  · intro ha
    have v := (hp i).valid _ (ha i)
    exact compulsory (by omega) (safe P hp) v (none a v)

theorem no_small_triple (size : Fintype.card α ≤ 2) (a b c : SP α)
    (va : Valid a) (vb : Valid b) : ¬Forbidden a b c := by
  intro bad
  have dis : Disjoint (a.1 ∪ b.1) a.2 := disjoint_union_left.mpr
    ⟨va.2, by rw [bad.1]; exact vb.2⟩
  have upper := card_le_univ ((a.1 ∪ b.1) ∪ a.2)
  rw [card_union_of_disjoint dis, card_union_of_disjoint bad.2.2.2.1] at upper
  have posA := card_pos.mpr va.1
  have posB := card_pos.mpr vb.1
  have posH := card_pos.mpr (ne_empty_iff_nonempty.mp bad.2.2.1)
  omega

variable {R : Rule α ι} {U : Finset ι → Prop}

theorem pair_sufficient (size : Fintype.card α = 2) (full : U univ)
    (pair : ∀ A B, U A → U B → ∃ i, i ∈ A ∧ i ∈ B)
    (rep : Represents R (fun _ => U)) : Principles R := by
  have all (P : Profile α ι) (hp : Ballots P) (a : SP α) (ha : ∀ i, a ∈ P i) : a ∈ R P := by
    obtain ⟨i, _⟩ := pair _ _ full full
    exact (rep P hp a).mpr ⟨(hp i).valid _ (ha i), (all_votes ha).symm ▸ full⟩
  constructor
  · intro P hp
    have valid : ∀ a ∈ R P, Valid a := fun a ha => ((rep P hp a).mp ha).1
    refine ⟨valid, all P hp _ (fun i => (hp i).root), fun x => all P hp _ (fun i => (hp i).tips x),
      ?_, ?_, fun a ha b hb c _ => no_small_triple size.le a b c (valid a ha) (valid b hb)⟩
    · intro a _ hn
      exact all P hp _ fun i => compulsory size.le (hp i)
        ⟨ne_empty_iff_nonempty.mp hn, disjoint_empty_right _⟩ rfl
    · intro a ha b hb hne
      obtain ⟨i, hi, hj⟩ := pair _ _ ((rep P hp a).mp ha).2 ((rep P hp b).mp hb).2
      exact (hp i).pairs a ((mem_votes _ _ i).mp hi) b ((mem_votes _ _ i).mp hj) hne
  · intro F hf
    ext a
    constructor
    · intro ha
      have hA := ((rep _ (fun _ => hf) a).mp ha).2
      obtain ⟨i, hi, _⟩ := pair _ _ hA hA
      exact (mem_votes _ _ i).mp hi
    · intro ha
      exact all _ (fun _ => hf) _ (fun _ => ha)
  · intro P Q hp hq a b va vb _ hv
    rw [rep P hp, rep Q hq, hv, and_iff_right va, and_iff_right vb]

theorem pair_representation (size : Fintype.card α = 2) (R : Rule α ι) :
    Principles R ↔ ∃! U : Finset ι → Prop, U univ ∧
      (∀ A B, U A → U B → ∃ i, i ∈ A ∧ i ∈ B) ∧ Represents R (fun _ => U) := by
  constructor
  · intro h
    have rep := induced_represents h
    let U := induced R true
    have full : U univ := by
      obtain ⟨e⟩ := PairTest.embed size
      let F := extendBallot e (PairTest.ballot true false)
      have ok := PairTest.ballot_ok true false (by decide)
      have hf : Compatible F := extend_compatible e ok
      have hv : liftPair e PairTest.r ∈ F :=
        (lift_mem e ok _).mpr ((PairTest.ballot_mem _ _).1.mpr rfl)
      exact ⟨fun _ => F, liftPair e PairTest.r, fun _ => hf, hf.valid _ hv,
        (lift_kind e _).trans (by decide), all_votes (fun _ => hv),
        by rw [h.unanimous _ hf]; exact hv⟩
    have single : Represents R (fun _ => U) := by
      intro P hp a
      by_cases ha : a.2 = ∅
      · constructor
        · intro ho
          have va := (h.safe P hp).valid a ho
          have hv := all_votes (P := P) (a := a) (fun i => compulsory size.le (hp i) va ha)
          exact ⟨va, hv.symm ▸ full⟩
        · exact fun hv => compulsory size.le (h.safe P hp) hv.1 ha
      · have eq := rep P hp a
        rw [(kind_true a).mpr ha] at eq
        exact eq
    refine ⟨U, ⟨full, ?_, single⟩, ?_⟩
    · intro A B hA hB
      by_contra hn
      obtain ⟨P, a, b, hp, va, vb, ka, kb, vA, vB, ne, bad⟩ := PairTest.witness size A B hn
      exact bad ((h.safe P hp).pairs _ (single.picks hp va ka vA hA)
        _ (single.picks hp vb kb vB hB) ne)
    · rintro V ⟨_, _, rV⟩
      funext A
      obtain ⟨P, a, _, hp, va, _, _, _, vA, _⟩ :=
        PairTest.witness size A ∅ (by simp)
      have eq := (rV P hp a).symm.trans (single P hp a)
      rw [and_iff_right va, and_iff_right va, vA] at eq
      exact propext eq
  · rintro ⟨_, ⟨full, pair, rep⟩, _⟩
    exact pair_sufficient size full pair rep

end QuotaConsensus
