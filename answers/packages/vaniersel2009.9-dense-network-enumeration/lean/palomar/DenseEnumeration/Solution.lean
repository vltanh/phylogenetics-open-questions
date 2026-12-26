module
public import DenseEnumeration.Results
public section

namespace DenseEnumerationChallenge
open DenseEnumeration

theorem laminar (A : Taxa) (P : Profile) (hd : dense A P) (C D : Taxa)
    (hc : C ∈ sn P A) (he : D ∈ sn P A) : Disjoint C D ∨ C ⊆ D ∨ D ⊆ C :=
  DenseEnumeration.laminar A P hd C D hc he

theorem sn_count (A : Taxa) (P : Profile) (hd : dense A P) (hn : A.Nonempty) :
    (sn P A).card ≤ 2*A.card :=
  DenseEnumeration.sn_count A P hd hn

theorem home_choice_bound (S : Taxa) (P : Profile) (r : Nat) (hd : dense S P) :
    (homeChoices P r S).card ≤ (2*S.card+1)^r :=
  DenseEnumeration.home_choice_bound S P r hd

theorem home_localization (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (hd : dense X P) (hr : Reduced N)
    (hb : N.blob B ∧ N.root ∈ B) (order : List Nat) (ho : reverseOrder N B order) :
    order.map (home N X B) ++ [home N X B N.root] ∈ homeChoices P order.length X :=
  DenseEnumeration.home_localization X B P Q N k hw hd hr hb order ho

theorem side_localization (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (hd : dense X P) (hr : Reduced N)
    (hb : N.blob B ∧ N.root ∈ B) (v u w : Nat) (hv : v = N.root ∨ v ∈ retics N B)
    (hu : u ∈ B) (he : w ∈ B) (huw : reachable N.arcs u w) :
    let H := home N X B v
    descendants N H u \ descendants N H w ∈ differences P H :=
  DenseEnumeration.side_localization X B P Q N k hw hd hr hb v u w hv hu he huw

theorem side_candidates (A : Taxa) (P : Profile) (hd : dense A P) :
    (differences P A).card ≤ (2*A.card+1)^2 :=
  DenseEnumeration.side_candidates A P hd

theorem polynomial_rank_access :
    ∃ d : Nat, ∀ k : Nat, ∃ c : Nat, ∀ (n : Nat) (P Q : Profile),
      2 ≤ n → dense (Finset.range n) P → WellFormed (Finset.range n) Q →
      ∃ (m : Nat) (C : Circuit), representation k n P Q C m ∧
        C.size ≤ c*(n+P.card+Q.card+2)^(d*(k+1)) :=
  DenseEnumeration.polynomial_rank_access

end DenseEnumerationChallenge
