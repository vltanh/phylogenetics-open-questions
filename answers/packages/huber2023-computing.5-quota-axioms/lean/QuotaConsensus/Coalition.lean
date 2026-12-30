module

public import QuotaConsensus.Obstructions

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


variable {W : Families ι} {R : Rule α ι}

theorem elect_represents (U : Families ι) : Represents (elect U : Rule α ι) U := by
  intro P _ a
  simp [elect]

omit [Fintype α] in
theorem kind_true (a : SP α) : kind a = true ↔ a.2 ≠ ∅ := by simp [kind]

omit [Fintype α] in
theorem kind_stem (a : SP α) : kind (stem a) = false := by simp [kind, stem]

theorem Admissible.ordinary (hW : Admissible W) {b : Bool} {A : Finset ι}
    (hA : W b A) : W false A := by
  cases b
  · exact hA
  · exact hW.cross A A hA (Subset.refl _)

theorem Admissible.whole (hW : Admissible W) (b : Bool) : W b univ := by
  cases b
  · exact hW.ordinary hW.full
  · exact hW.full

theorem Admissible.meet (hW : Admissible W) {b c : Bool} {A B : Finset ι}
    (hA : W b A) (hB : W c B) : ∃ i, i ∈ A ∧ i ∈ B :=
  hW.pair A B (hW.ordinary hA) (hW.ordinary hB)

omit [Fintype α] in
theorem all_votes {P : Profile α ι} {a : SP α} (h : ∀ i, a ∈ P i) :
    votes P a = univ := eq_univ_of_forall fun i => (mem_votes P a i).mpr (h i)

theorem sufficient (rep : Represents R W) (hW : Admissible W) : Principles R := by
  have every (P : Profile α ι) (hp : Ballots P) (a : SP α) (h : ∀ i, a ∈ P i) :
      a ∈ R P := by
    have hA : W (kind a) (votes P a) := (all_votes h).symm ▸ hW.whole (kind a)
    obtain ⟨i, _⟩ := hW.meet hA hA
    exact (rep P hp a).mpr ⟨(hp i).valid _ (h i), hA⟩
  constructor
  · intro P hp
    refine ⟨fun a ha => ((rep P hp a).mp ha).1, every P hp _ (fun i => (hp i).root),
      fun x => every P hp _ (fun i => (hp i).tips x), ?_, ?_, ?_⟩
    · intro a ha hn
      have hA := ((rep P hp a).mp ha).2
      rw [(kind_true a).mpr hn] at hA
      apply (rep P hp _).mpr
      refine ⟨⟨ne_empty_iff_nonempty.mp hn, disjoint_empty_right _⟩, ?_⟩
      rw [kind_stem]
      refine hW.cross _ _ hA ?_
      intro i hi
      exact (mem_votes _ _ i).mpr ((hp i).stems _ ((mem_votes _ _ i).mp hi) hn)
    · intro a ha b hb hne
      obtain ⟨i, hi, hj⟩ := hW.meet ((rep P hp a).mp ha).2 ((rep P hp b).mp hb).2
      exact (hp i).pairs a ((mem_votes _ _ i).mp hi) b ((mem_votes _ _ i).mp hj) hne
    · intro a ha b hb c hc bad
      have hA := ((rep P hp a).mp ha).2
      have hB := ((rep P hp b).mp hb).2
      have hC := ((rep P hp c).mp hc).2
      rw [(kind_true a).mpr bad.2.2.1] at hA
      rw [(kind_true b).mpr (by rw [← bad.1]; exact bad.2.2.1)] at hB
      rw [(kind_true c).mpr (by rw [← bad.2.1, ← bad.1]; exact bad.2.2.1)] at hC
      obtain ⟨i, hi, hj, hk⟩ := hW.triple _ _ _ hA hB hC
      exact (hp i).triples a ((mem_votes _ _ i).mp hi) b ((mem_votes _ _ i).mp hj)
        c ((mem_votes _ _ i).mp hk) bad
  · intro F hf
    ext a
    constructor
    · intro ha
      have hA := ((rep _ (fun _ => hf) a).mp ha).2
      obtain ⟨i, hi, _⟩ := hW.meet hA hA
      exact (mem_votes _ _ i).mp hi
    · intro ha
      exact every _ (fun _ => hf) _ (fun _ => ha)
  · intro P Q hp hq a b va vb hk hv
    rw [rep P hp, rep Q hq, hk, hv, and_iff_right va, and_iff_right vb]

theorem induced_represents (h : Principles R) : Represents R (induced R) := by
  intro P hp a
  constructor
  · intro ha
    have va := (h.safe P hp).valid a ha
    exact ⟨va, P, a, hp, va, rfl, rfl, ha⟩
  · rintro ⟨va, Q, b, hq, vb, hk, hv, hb⟩
    exact (h.neutral Q P hq hp b a vb va hk hv).mp hb

theorem Represents.picks (rep : Represents R W) {P : Profile α ι} (hp : Ballots P)
    {a : SP α} (va : Valid a) {b : Bool} (hk : kind a = b)
    {A : Finset ι} (hv : votes P a = A) (ha : W b A) : a ∈ R P := by
  rw [rep P hp a, hk, hv]
  exact ⟨va, ha⟩

theorem necessary (size : 3 ≤ Fintype.card α) (h : Principles R) (rep : Represents R W) :
    Admissible W := by
  constructor
  · obtain ⟨e⟩ := Tests.embed size
    let F := extendBallot e (Tests.dependent true true)
    have hv : Compatible F := extend_compatible e (Tests.dependent_ok true true id)
    have hi : liftPair e Tests.d ∈ F :=
      (lift_mem e (Tests.dependent_ok true true id) _).mpr ((Tests.dependent_mem _ _).1.mpr rfl)
    have hin : liftPair e Tests.d ∈ R (fun _ => F) := by
      rw [h.unanimous _ hv]
      exact hi
    have hA := ((rep _ (fun _ => hv) _).mp hin).2
    rwa [lift_kind, show kind Tests.d = true by decide,
      all_votes (P := fun _ : ι => F) (a := liftPair e Tests.d) (fun _ => hi)] at hA
  · intro A B hA hB
    by_contra hn
    obtain ⟨P, a, b, hp, va, vb, ka, kb, h1, h2, ne, bad⟩ := Tests.ordinary_profile size A B hn
    exact bad ((h.safe P hp).pairs _ (rep.picks hp va ka h1 hA)
      _ (rep.picks hp vb kb h2 hB) ne)
  · intro A B C hA hB hC
    by_contra hn
    obtain ⟨P, a, b, c, hp, va, vb, vc, ka, kb, kc, h1, h2, h3, bad⟩ :=
      Tests.reticulate_profile size A B C hn
    exact (h.safe P hp).triples _ (rep.picks hp va ka h1 hA)
      _ (rep.picks hp vb kb h2 hB) _ (rep.picks hp vc kc h3 hC) bad
  · intro A B hA sub
    obtain ⟨P, a, hp, va, ka, h1, h2⟩ := Tests.dependent_profile size A B sub
    have mem := (h.safe P hp).stems _ (rep.picks hp va ka h1 hA) ((kind_true _).mp ka)
    have hB := ((rep P hp _).mp mem).2
    rwa [kind_stem, h2] at hB

theorem unique_family (size : 3 ≤ Fintype.card α) {U : Families ι}
    (rep : Represents R W) (other : Represents R U) : W = U := by
  funext b A
  obtain ⟨a, va, hk, any⟩ := Tests.realise (ι := ι) size b
  obtain ⟨P, hp, hv⟩ := any A
  exact propext (by
    have bridge := (rep P hp a).symm.trans (other P hp a)
    rwa [and_iff_right va, and_iff_right va, hk, hv] at bridge)

theorem representation (size : 3 ≤ Fintype.card α) (R : Rule α ι) :
    Principles R ↔ ∃! W : Families ι, Admissible W ∧ Represents R W := by
  constructor
  · intro h
    have rep := induced_represents h
    exact ⟨_, ⟨necessary size h rep, rep⟩, fun _ hw => unique_family size hw.2 rep⟩
  · rintro ⟨_, ⟨hW, rep⟩, _⟩
    exact sufficient rep hW

end QuotaConsensus
