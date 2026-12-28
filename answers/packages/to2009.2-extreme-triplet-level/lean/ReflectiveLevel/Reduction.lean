module

public import ReflectiveLevel.ControlMasks
public import ReflectiveLevel.CoverLower

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

theorem comb_profile (n : ℕ) : ReflectCap (Hard.comb (n+1)) 0 :=
  Hard.tree_comb n

theorem full_input {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (n : ℕ) :
    ReflectCap (Hard.Input G d U n) (2 * Fintype.card (Hard.Mob V D)) ∧
      SNTrivial (Hard.Input G d U n) := by
  have r := Hard.input_reflects G d tree n
  exact ⟨r,Hard.trivial_input (show Reflective _ from ⟨_,r⟩).data.2.1⟩

theorem cover_upper {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (n : ℕ) (C : Finset V)
    (h : Hard.Cover G C) :
    Budget (Hard.Input G d U n) (Fintype.card (Hard.Mob V D) + 4 * C.card + 3) := by
  obtain ⟨H⟩ := Hard.design h
  exact (Hard.settings_serve H d U n).top tree (Hard.controls tree H n d)

theorem cover_lower {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V)
    (distinct : ∀ e, G e false ≠ G e true) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (b n : ℕ)
    (long : sides b < n) (fit : ConsistentCap (Hard.Input G d U n) b) :
    ∃ A : Finset (Hard.Copy V), A.card + 2 * Fintype.card (Hard.Mob V D) ≤ 2 * b ∧
      ∀ e : Hard.Copy D, Hard.endpoint G e false ∈ A ∨ Hard.endpoint G e true ∈ A := by
  have r := (full_input G d U tree n).1
  exact Hard.copies_lower distinct (show Reflective _ from ⟨_,r⟩).data.2.1 long fit

theorem cover_equivalence {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V)
    (distinct : ∀ e, G e false ≠ G e true) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (k : ℕ) :
    Hard.coverAt G k ↔ ConsistentCap (Hard.Instance G d U k) (Hard.threshold V D k) := by
  have r := full_input G d U tree (Hard.span V D k)
  constructor
  · rintro ⟨C,le,h⟩
    obtain ⟨s,N,b,m,fit⟩ := cover_upper G d U tree (Hard.span V D k) C h
    exact (budget_iff r.2).mpr ⟨s,N,b,by unfold Hard.threshold;omega,fit⟩
  exact Hard.necessity distinct (show Reflective _ from ⟨_,r.1⟩).data.2.1

theorem vertex_cover_reduction {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V)
    (distinct : ∀ e, G e false ≠ G e true) (d : V) {n : ℕ}
    (order : Hard.Block V → Fin (n+1)) (inj : Function.Injective order) (k : ℕ) :
    Reflective (Hard.table G d order k) ∧ SNTrivial (Hard.table G d order k) ∧
      (Hard.coverAt G k ↔ ConsistentCap (Hard.table G d order k) (Hard.threshold V D k)) := by
  have : Nonempty V := ⟨d⟩
  have tree := (comb_profile n).pull inj
  have r := full_input G d _ tree (Hard.span V D k)
  exact ⟨⟨_,r.1⟩,r.2,cover_equivalence G distinct d _ tree k⟩

theorem instance_size (V D : Type) [Fintype V] [Fintype D] (k : ℕ) :
    Fintype.card (Hard.Mob V D) = 8 * Fintype.card V + 8 * Fintype.card D ∧
    Fintype.card (Hard.Label V D (Hard.span V D k)) =
      (8 * Fintype.card V + 1) * (5 * Hard.threshold V D k + 4) +
        Fintype.card (Hard.Mob V D) := by
  have card (V : Type) [Fintype V] : Fintype.card (Hard.Copy V) = 8 * Fintype.card V := by
    simp only [Hard.Copy,Hard.Block,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin];omega
  constructor
  · simp only [Hard.Mob,Fintype.card_sum,card]
  unfold Hard.Label Hard.Fixed Hard.Zone
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,card,Fintype.card_fin]
  rfl

theorem local_certificates {X : Type} [Fintype X] (T : Profile X)
    (h : Reflective T) (H : Hierarchy X) (valid : ValidHierarchy T H) (k : ℕ) :
    ConsistentCap T k ↔ ∀ A, SNSet T A → 2 ≤ A.card →
      TestCap (Quotient T H A) (min k (H.arity A - 1)) := by
  obtain ⟨ne,w,d⟩ := h.data
  have u := uniform_reflection h valid
  rw [factor_with_nonempty T w d H valid u k,and_iff_right ne]
  constructor
  · intro p A sn big
    have m : Node T H A := ⟨w,d,valid,sn,big⟩
    apply (complete_test _ _).mpr
    by_cases low : k ≤ H.arity A - 1
    · rw [min_eq_left low]
      exact (budget_iff m.trivial).mp (p A sn big)
    rw [min_eq_right (le_of_not_ge low)]
    have := (m.inherited u h).data.1
    obtain ⟨s,N,b,_,r,e⟩ := universal (X:=Fin (H.arity A))
    rw [Fintype.card_fin] at r
    exact ⟨s,N,b,r,by rw [e];exact fun _ _ _ t => t.1⟩
  intro p A sn big
  have m : Node T H A := ⟨w,d,valid,sn,big⟩
  obtain ⟨s,N,b,r,c⟩ := (complete_test _ _).mp (p A sn big)
  exact (budget_iff m.trivial).mpr ⟨s,N,b,r.trans (min_le_left _ _),c⟩

end ReflectiveLevel
