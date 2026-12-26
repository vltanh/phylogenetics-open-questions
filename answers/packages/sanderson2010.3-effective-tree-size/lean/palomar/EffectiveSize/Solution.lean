module
public import EffectiveSize.Main

@[expose] public section

namespace EffectiveSizeChallenge
open EffectiveSize
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

theorem large_decisive_iff (S : Finset (Taxon V)) (hn : 5≤S.card) :
    Decisive (Coverage G) S ↔ PairwiseCompatible G S := by
  exact EffectiveSize.large_decisive_iff G S hn

theorem four_exact (cover : Finset (Taxon V) → Prop) (S : Finset (Taxon V)) (card : S.card=4) :
    Decisive cover S ↔ cover S := by
  exact EffectiveSize.four_exact cover S card

theorem exact_value [Fintype V] [Nonempty V] (omegaG : ℕ)
    (optimal : IsGreatest {k : ℕ | ∃ C : Finset V, Clique G C ∧ C.card=k} omegaG) :
    IsGreatest {s : ℕ | ∃ S : Finset (Taxon V), Decisive (Coverage G) S ∧ S.card=s}
      (omegaG+3) ∧ PairsCovered (Coverage G) := by
  exact EffectiveSize.exact_value G omegaG optimal

theorem all_largest [Fintype V] [Nonempty V] (omegaG : ℕ) (big : 2≤omegaG)
    (optimal : IsGreatest {k : ℕ | ∃ C : Finset V, Clique G C ∧ C.card=k} omegaG)
    (S : Finset (Taxon V)) :
    (Decisive (Coverage G) S ∧ S.card=omegaG+3) ↔
    ∃ C : Finset V, Clique G C ∧ C.card=omegaG ∧ S=extended C := by
  exact EffectiveSize.all_largest G omegaG big optimal S

theorem read_edge (x y : V) (ne : x≠y) : Coverage G (readQuartet x y) ↔ G.Adj x y := by
  exact EffectiveSize.read_edge G x y ne

theorem extract_ratio [Fintype V] [Nonempty V] (S : Finset (Taxon V))
    (d : Decisive (Coverage G) S) :
    ∃ C : Finset V, Clique G C ∧ S.card≤C.card+3 ∧ S.card≤4*C.card := by
  exact EffectiveSize.extract_ratio G S d

theorem threshold [Fintype V] [Nonempty V] (k : ℕ) :
    (∃ C : Finset V, Clique G C ∧ k≤C.card) ↔
    (∃ S : Finset (Taxon V), Decisive (Coverage G) S ∧ k+3≤S.card) := by
  exact EffectiveSize.threshold G k

end EffectiveSizeChallenge
