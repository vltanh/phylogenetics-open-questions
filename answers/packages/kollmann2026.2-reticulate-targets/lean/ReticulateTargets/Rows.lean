module

public import ReticulateTargets.PortAction

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {a b c x y : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}
    {σ : Perm}

def wins (B : Network) (S : List Pair) := (B.reduce S).root

def Ends (B : Network) (S : List Pair) (x : ℕ) := B.reduce S = tip x

lemma ends_iff : Ends B S x ↔ (B.reduce S).arcs = ∅ ∧ wins B S = x := by
  constructor
  · intro he
    rw [Ends] at he
    rw [wins,he]
    exact ⟨rfl,rfl⟩
  rintro ⟨e,h⟩
  exact ext h e

lemma ends_ordinary : Reduced B H S false ↔ ∃ x, Ends H S x := by
  simp [ends_iff,Reduced]

lemma ends_survival : Reduced B H S true ↔ Ends H S (wins B S) := by
  simp [ends_iff,Reduced,wins,eq_comm]

lemma MinimalReduction.ends (h : MinimalReduction B S) : Ends B S (wins B S) :=
  ends_iff.mpr ⟨h.2.2,rfl⟩

lemma MinimalReduction.winner (h : MinimalReduction B S) (hb : B.Binary) :
    wins B S ∈ B.leaves := by
  apply hb.reduce_subset S
  rw [show B.reduce S = tip (wins B S) from h.ends, tip_leaves,mem_singleton]

lemma MinimalReduction.label (h : MinimalReduction B S) (hp : p ∈ S) :
    p.1 ≠ p.2 ∧ p.1 ∈ B.leaves ∧ p.2 ∈ B.leaves := h.1.1 _ hp

lemma MinimalReduction.cons (h : MinimalReduction (B.pick p) S)
    (hb : B.Binary) (he : B.pick p ≠ B) : MinimalReduction B (p::S) :=
  minimal_of_finish hb (by rw [Effective];exact ⟨he,h.2.1⟩) h.2.2

lemma MinimalReduction.tail (h : MinimalReduction B (p::S)) (hb : B.Binary) :
    MinimalReduction (B.pick p) S :=
  minimal_of_finish (hb.pick p) (by have he := h.2.1;rw [Effective] at he;exact he.2) h.2.2

lemma MinimalReduction.first (h : MinimalReduction B (p::S)) : ∃ e, B.PickAt p e := by
  have he := h.2.1
  rw [Effective] at he
  exact (B.pick_cases p).resolve_left he.1

lemma minimal_empty (hb : B.Binary) (he : B.arcs = ∅) : MinimalReduction B [] :=
  minimal_of_finish hb (by simp [Effective]) he

lemma MinimalReduction.no_first (h : MinimalReduction B S) (hb : B.Binary)
    (tc : TreeChildSequence S) (hp : p ∈ S) : p.1 ≠ wins B S := by
  induction S generalizing B with
  | nil => simp at hp
  | cons q S ih =>
    obtain ⟨_,he⟩ := h.first
    rw [TreeChildSequence] at tc
    rcases List.mem_cons.mp hp with eq|hp'
    · subst p
      cases S with
      | nil =>
        have hw : wins B [q] = q.2 := empty_root h.2.2 (he.keep hb he.second he.ne.symm)
        rw [hw];exact he.ne
      | cons a S =>
        have ht := h.tail hb
        have eq := final_second (hb.pick q) ht.2.1 ht.2.2
        have hx := List.getLast_mem (l := a::S) (by simp)
        have hne := tc.1 _ hx
        rw [List.getLast?_eq_some_getLast (by simp),Option.map_some,Option.some.injEq] at eq
        exact fun e => hne (eq.trans e.symm)
    exact ih (h.tail hb) (hb.pick q) tc.2 hp'

lemma tc_sublist (ht : I.Sublist S) (tc : TreeChildSequence S) : TreeChildSequence I := by
  induction ht with
  | slnil => exact tc
  | cons _ _ ih => rw [TreeChildSequence] at tc;exact ih tc.2
  | cons_cons _ h ih =>
    rw [TreeChildSequence] at tc ⊢
    exact ⟨fun _ hp => tc.1 _ (h.subset hp),ih tc.2⟩

lemma tc_map (σ : Perm) (S : List Pair) :
    TreeChildSequence (S.map (act σ)) ↔ TreeChildSequence S := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    rw [List.map_cons,TreeChildSequence,TreeChildSequence,ih]
    refine and_congr_left' ?_
    constructor
    · intro h q hq e
      exact h _ (List.mem_map_of_mem hq) (congrArg σ e)
    intro h q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact σ.injective.ne (h _ hr)

lemma tc_append (hi : TreeChildSequence I) (ho : TreeChildSequence O)
    (pair : ∀ p ∈ I, ∀ q ∈ O, q.2 ≠ p.1) : TreeChildSequence (I ++ O) := by
  induction I with
  | nil => exact ho
  | cons p I ih =>
    rw [TreeChildSequence] at hi
    rw [List.cons_append,TreeChildSequence]
    exact ⟨fun q hq => (List.mem_append.mp hq).elim (hi.1 q)
      (pair _ List.mem_cons_self q),ih hi.2 (fun a ha => pair a (List.mem_cons_of_mem _ ha))⟩

lemma Network.Binary.ren_reduce (h : B.Binary) (σ : Perm) (S : List Pair) :
    (B.ren σ).reduce (S.map (act σ)) = (B.reduce S).ren σ := by
  induction S generalizing B with
  | nil => rfl
  | cons p S ih =>
    rw [List.map_cons,reduce_cons,reduce_cons,← ren_pick σ h]
    exact ih (h.pick p)

lemma MinimalReduction.rename (h : MinimalReduction B S) (hb : B.Binary) (σ : Perm) :
    MinimalReduction (B.ren σ) (S.map (act σ)) := by
  apply minimal_of_finish (hb.ren σ)
  · have he := h.2.1
    clear h
    induction S generalizing B with
    | nil => simp [Effective]
    | cons p S ih =>
      rw [Effective] at he
      rw [List.map_cons,Effective,← ren_pick σ hb]
      exact ⟨fun e => he.1 (by simpa using congrArg (ren · σ.symm) e),ih (hb.pick p) he.2⟩
  rw [hb.ren_reduce,ren_arcs_empty]
  exact h.2.2

end
end ReticulateTargets
