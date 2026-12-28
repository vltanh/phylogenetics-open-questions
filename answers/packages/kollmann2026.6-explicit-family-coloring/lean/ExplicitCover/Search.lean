module

public import ExplicitCover.VerifyRun
public import ExplicitCover.Listed

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Raw

/-- `lem:check` Deterministic contraction and replay verify a bounded certificate. -/
theorem Proof.verify {α : Type} (N : Network) (h : N.Binary) (F : Finset α) (f : α → Network)
    (d : ∀ i ∈ F, (f i).Binary) (m : α → Bool) (t : Bool) (k : ℕ) (C : Finset (List Pick)) :
    N.verify F f m t k C = true ↔ C ∈ N.options F f m t k := by
  classical
  rw [Network.verify,decide_eq_true_eq,Network.options,mem_filter,mem_powerset]
  have hit (i : α) (hi : i ∈ F) (S : List Pick) :
      (((f i).run S).arcs = ∅ ∧
        (m i = true → (N.run S).root = ((f i).run S).root)) ↔ Reduced N (f i) S (m i) := by
    rw [Network.run_eq h, Network.run_eq (d i hi)]
    rfl
  constructor
  · rintro ⟨c,a,w⟩
    refine ⟨fun S hS => Network.mem_candidates.mpr
      ((Network.passes_binary h _ _).mp (a _ hS)),c,?_⟩
    intro i hi
    obtain ⟨S,z,r⟩ := w i hi
    exact ⟨S,z,(hit i hi _).mp r⟩
  rintro ⟨a,c,w⟩
  refine ⟨c,fun S hS => ?_,?_⟩
  · have z := Network.mem_candidates.mp (a hS)
    exact (Network.passes_binary h _ _).mpr z
  intro i hi
  obtain ⟨S,z,r⟩ := w i hi
  exact ⟨S,z,(hit i hi _).mpr r⟩

/-- `thm:execute` An executable budget test for arbitrary listed binary networks. -/
theorem Proof.search {α : Type} (N : Network) (h : N.Binary) (F : Finset α) (f : α → Network)
    (d : ∀ i ∈ F, (f i).Binary) (m : α → Bool) (t : Bool) (k : ℕ) :
    N.search F f m t k = true ↔ N.Entries F f m t k := by
  classical
  simp only [Network.search,decide_eq_true_eq,filter_nonempty_iff,Proof.entry_search]
  constructor
  · rintro ⟨_,_,C,_,z⟩
    exact ⟨C,(Proof.verify _ h _ _ d _ _ _ _).mp z⟩
  rintro ⟨C,z⟩
  obtain ⟨a,b,_⟩ := mem_filter.mp z
  refine ⟨C.card,mem_range.mpr (Nat.lt_succ_of_le b),C,mem_powersetCard.mpr ⟨?_,rfl⟩,
    (Proof.verify _ h _ _ d _ _ _ _).mpr z⟩
  intro S hS
  have u := mem_powerset.mp a hS
  exact mem_filter.mpr ⟨(mem_filter.mp u).1,
    (Network.passes_binary h _ _).mpr (Network.mem_candidates.mp u)⟩

end ExplicitCover
