module

public import QuotaConsensus.Coalition
public import QuotaConsensus.QuotaDefs

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


def pin (i : ι) : Option α ↪ α ⊕ ι where
  toFun
    | none => Sum.inr i
    | some x => Sum.inl x
  inj' x y h := by cases x <;> cases y <;> simp_all

def tag (P : Profile α ι) : Profile (α ⊕ ι) ι :=
  fun i => extendBallot (pin i) (extendBallot Function.Embedding.some (P i))

theorem tag_ok {P : Profile α ι} (hp : Ballots P) : Ballots (tag P) :=
  fun i => extend_compatible _ (extend_compatible _ (hp i))

omit [Fintype α] [Fintype ι] [DecidableEq α] in
theorem pin_tag {i j : ι} {A : Finset (Option α)} (h : Sum.inr i ∈ A.map (pin j)) : j = i := by
  obtain ⟨x, _, he⟩ := mem_map.mp h
  cases x
  · exact Sum.inr.inj he
  · exact (Sum.inl_ne_inr he).elim

theorem tag_injective {P : Profile α ι} (hp : Ballots P) : Function.Injective (tag P) := by
  intro i j he
  let U := univ.map (pin i : Option α ↪ α ⊕ ι)
  have hi : Sum.inr i ∈ U := mem_map.mpr ⟨none, mem_univ _, rfl⟩
  have hm : (U, ∅) ∈ tag P i := by
    have hh := (extend_compatible Function.Embedding.some (hp i)).root
    exact (extend_mem _).mpr (Or.inr (Or.inr ⟨_, hh, by simp [U, liftPair]⟩))
  rw [he] at hm
  rcases (extend_mem (pin j)).mp hm with eq | ⟨z, eq⟩ | ⟨b, _, eq⟩
  · have u : U = univ := congrArg Prod.fst eq
    exact pin_tag (A := univ) (show Sum.inr j ∈ U by rw [u]; exact mem_univ _)
  · obtain ⟨x, _⟩ := ((hp i).valid _ (hp i).root).1
    have hx : Sum.inl x ∈ U := mem_map.mpr ⟨some x, mem_univ _, rfl⟩
    have u : U = {z} := congrArg Prod.fst eq
    rw [u, mem_singleton] at hi hx
    exact (Sum.inl_ne_inr (hx.trans hi.symm)).elim
  · have u : U = b.1.map (pin j) := congrArg Prod.fst eq
    rw [u] at hi
    exact (pin_tag hi).symm

theorem tag_votes {P : Profile α ι} (hp : Ballots P) (a : SP α) :
    votes (tag P) (liftPair Function.Embedding.inl a) = votes P a := by
  ext i
  rw [mem_votes, mem_votes]
  have eq : liftPair (pin i) (liftPair Function.Embedding.some a) =
      liftPair (Function.Embedding.inl : α ↪ α ⊕ ι) a := by
    simp only [liftPair, map_map]
    rfl
  rw [← eq]
  exact (lift_mem (pin i) (extend_compatible _ (hp i)) _).trans (lift_mem _ (hp i) _)

omit [Fintype α] in
theorem lift_valid_iff {β : Type*} [DecidableEq β] (e : α ↪ β) (a : SP α) :
    Valid (liftPair e a) ↔ Valid a := by simp only [Valid, liftPair, map_nonempty, disjoint_map]

theorem tag_elect {P : Profile α ι} (hp : Ballots P) (W : Families ι) (a : SP α) :
    liftPair Function.Embedding.inl a ∈ elect W (tag P) ↔ a ∈ elect W P := by
  rw [elect_represents _ (tag P) (tag_ok hp), elect_represents _ P hp,
    lift_valid_iff, lift_kind, tag_votes hp]

theorem pullback_safe {P : Profile α ι} (hp : Ballots P) {W : Families ι} (h : W false univ)
    (safe : Compatible (elect W (tag P))) [Nonempty ι] :
    Compatible (elect W P) := by
  let e : α ↪ α ⊕ ι := Function.Embedding.inl
  have mem (a : SP α) : liftPair e a ∈ elect W (tag P) ↔ a ∈ elect W P := tag_elect hp W a
  have full (a : SP α) (kindA : kind a = false) (hA : ∀ i, a ∈ P i) : a ∈ elect W P := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (elect_represents _).picks hp ((hp i).valid _ (hA i)) kindA (all_votes hA) h
  refine ⟨fun a ha => ((elect_represents _ P hp a).mp ha).1,
    full _ (by simp [kind]) (fun i => (hp i).root),
    fun x => full _ (by simp [kind]) (fun i => (hp i).tips x), ?_, ?_, ?_⟩
  · intro a ha hn
    apply (mem _).mp
    rw [show liftPair e (stem a) = stem (liftPair e a) by simp [liftPair, stem]]
    exact safe.stems _ ((mem _).mpr ha) (by simpa [liftPair] using hn)
  · intro a ha b hb hne
    exact (lift_pair e a b).mp (safe.pairs _ ((mem _).mpr ha) _ ((mem _).mpr hb)
      (fun he => hne (lift_injective e he)))
  · intro a ha b hb c hc bad
    exact safe.triples _ ((mem _).mpr ha) _ ((mem _).mpr hb)
      _ ((mem _).mpr hc) ((lift_forbidden e a b c).mpr bad)

theorem distinct_test [Nonempty ι] (W : Families ι) (full : ∀ b, W b univ)
    (empty : ∀ b, ¬W b ∅) : DistinctTest W ↔ Admissible W := by
  constructor
  · intro h
    have rep := elect_represents (α := Fin 3) W
    refine necessary (by decide : 3 ≤ Fintype.card (Fin 3)) ?_ rep
    constructor
    · intro P hp
      exact pullback_safe hp (full false) (h _ (tag_ok hp) (tag_injective hp))
    · intro F hf
      ext a
      rw [rep (fun _ => F) (fun _ => hf)]
      by_cases ha : a ∈ F
      · simp [ha, votes, full, hf.valid _ ha]
      · simp [ha, votes, empty]
    · intro P Q hp hq a b va vb hk hv
      rw [rep P hp, rep Q hq, hk, hv, and_iff_right va, and_iff_right vb]
  · exact fun hw P hp _ => (sufficient (elect_represents _) hw).safe P hp

end QuotaConsensus
