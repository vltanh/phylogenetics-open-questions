module

public import DenseEnumeration.Plan

@[expose] public section
namespace DenseEnumerationChallenge

open DenseEnumeration Finset

theorem laminar (A : Taxa) (P : Profile) (hd : dense A P) (C D : Taxa)
    (hc : C ∈ sn P A) (he : D ∈ sn P A) : Disjoint C D ∨ C ⊆ D ∨ D ⊆ C := by
  sorry

theorem sn_count (A : Taxa) (P : Profile) (hd : dense A P) (hn : A.Nonempty) :
    (sn P A).card ≤ 2*A.card := by
  sorry

theorem sn_count_total (A : Taxa) (P : Profile)
    (hd : ∀ q ∈ A.powersetCard 3, ∃ x ∈ q, (q,x) ∈ P) :
    (sn P A).card ≤ 2 * A.card + 1 := by
  sorry

theorem generating_pair (A : Taxa) (P : Profile) (hd : dense A P)
    (C : Taxa) (hc : C ∈ sn P A) (hn : 1 < C.card) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∀ D ∈ sn P A, x ∈ D → y ∈ D → C ⊆ D := by
  sorry

theorem home_choice_bound (S : Taxa) (P : Profile) (r : Nat) (hd : dense S P) :
    (homeChoices P r S).card ≤ (2*S.card+1)^r := by
  sorry

theorem homes_for_profile (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (wf : WellFormed X P)
    (hb : N.blob B ∧ N.root ∈ B) (order : List Nat) (ho : reverseOrder N B order) :
    order.map (home N X B) ++ [home N X B N.root] ∈ homeChoices P order.length X := by
  sorry

theorem home_localization (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (hd : dense X P) (hr : Reduced N)
    (hb : N.blob B ∧ N.root ∈ B) (order : List Nat) (ho : reverseOrder N B order) :
    order.map (home N X B) ++ [home N X B N.root] ∈ homeChoices P order.length X := by
  sorry

theorem side_for_profile (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (wf : WellFormed X P)
    (hb : N.blob B ∧ N.root ∈ B) (v u w : Nat) (hv : v = N.root ∨ v ∈ retics N B)
    (hu : u ∈ B) (he : w ∈ B) (huw : reachable N.arcs u w) :
    let H := home N X B v
    descendants N H u \ descendants N H w ∈ differences P H := by
  sorry

theorem side_localization (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (hd : dense X P) (hr : Reduced N)
    (hb : N.blob B ∧ N.root ∈ B) (v u w : Nat) (hv : v = N.root ∨ v ∈ retics N B)
    (hu : u ∈ B) (he : w ∈ B) (huw : reachable N.arcs u w) :
    let H := home N X B v
    descendants N H u \ descendants N H w ∈ differences P H := by
  sorry

theorem side_candidates (A : Taxa) (P : Profile) (hd : dense A P) :
    (differences P A).card ≤ (2*A.card+1)^2 := by
  sorry

theorem rank_bijection (p : Plan) : Nonempty (Fin (mass p) ≃ Ways p) := by
  sorry

theorem cost_bijection (p : Plan) (d : Nat) :
    Nonempty (Fin (coeff p d) ≃ {a // weight p a = d}) := by
  sorry

theorem mixed_radix (m n : Nat) (i : Fin (n*m)) :
    (finProdFinEquiv.symm i).2.val = i.val % m ∧
    (finProdFinEquiv.symm i).1.val = i.val / m := by
  sorry

theorem reachable_cost (p : Plan) (d : Nat) : 0 < coeff p d ↔ ∃ a, weight p a = d := by
  sorry

theorem ranked_models (X : Taxa) (spec : Network → Prop) (p : Plan)
    (assemble : Ways p → Network) (h : Models X spec p assemble) :
    Representatives X spec (mass p) := by
  sorry

theorem iso_hybrid_count (X : Taxa) (N M : Network)
    (hn : N.legal X) (hm : M.legal X) (h : Iso X N M) :
    hybridCount N = hybridCount M := by
  sorry

theorem ranked_by_cost (X : Taxa) (spec : Network → Prop) (p : Plan)
    (assemble : Ways p → Network) (h : Models X spec p assemble)
    (legal : ∀ N, spec N → N.legal X)
    (cost : ∀ w, hybridCount (assemble w) = weight p w) (d : Nat) :
    Representatives X (fun N => spec N ∧ hybridCount N = d) (coeff p d) := by
  sorry

end DenseEnumerationChallenge
