import StrictSupernetwork.Main
/-! Exact target statements, proved by the reviewed source library. -/

open StrictSupernetwork
namespace StrictSupernetworkChallenge
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem input_trees_valid :
    (∀ T ∈ profile, TreeEncoding T ∧ NoSingletonDomain T) ∧
    InitialEncoding profile initial ∧ initial.length = 16 ∧
    initial.Pairwise (fun p q => ¬ SameSplit p q) := by
  exact StrictSupernetwork.input_trees_valid

theorem source_algorithm_trace :
    ValidTrace initial witnessTrace ∧ witnessTrace.length = 14 ∧
    runTrace initial witnessTrace = terminal ∧
    (∀ p ∈ terminal, ValidSplit p ∧ FullOn «universe» p) := by
  exact StrictSupernetwork.source_algorithm_trace

theorem strict_counterexample :
    StrictOccurs «universe» profile terminal firstTarget ∧
    StrictOccurs «universe» profile terminal secondTarget ∧
    ¬ Compatible firstTarget secondTarget := by
  exact StrictSupernetwork.strict_counterexample

theorem exact_strict_output :
    ∀ p : Split Taxon, StrictOccurs «universe» profile terminal p ↔
      ∃ q ∈ strictSeven, SameSplit p q := by
  exact StrictSupernetwork.exact_strict_output

theorem full_first_persists {α : Type*} [DecidableEq α] (U : Finset α) (p q : Split α)
    (hp : FullOn U p) (hq : support q ⊆ U) (hz : RawZ p q) :
    zFirst p q = p := by
  exact StrictSupernetwork.full_first_persists U p q hp hq hz

theorem full_second_persists {α : Type*} [DecidableEq α] (U : Finset α) (p q : Split α)
    (hp : support p ⊆ U) (hq : FullOn U q) (hz : RawZ p q) :
    zSecond p q = q := by
  exact StrictSupernetwork.full_second_persists U p q hp hq hz

theorem arbitrary_block_counterexample {α : Type*} [DecidableEq α] [Fintype α]
    (f : α → Taxon) (hs : Function.Surjective f) :
    (∀ T ∈ profile.map (inflateTree f), TreeEncoding T) ∧
    RawZ (liftSplit f (splitOf [0,3] [1,2]))
      (liftSplit f (splitOf [0,1] [2,4])) ∧
    RawZ (liftSplit f (splitOf [0,2] [1,3]))
      (liftSplit f (splitOf [0,1] [3,4])) ∧
    zSecond (liftSplit f (splitOf [0,3] [1,2]))
      (liftSplit f (splitOf [0,1] [2,4])) = liftSplit f firstTarget ∧
    zSecond (liftSplit f (splitOf [0,2] [1,3]))
      (liftSplit f (splitOf [0,1] [3,4])) = liftSplit f secondTarget ∧
    FullOn (liftSet f «universe») (liftSplit f firstTarget) ∧
    FullOn (liftSet f «universe») (liftSplit f secondTarget) ∧
    Unanimous (profile.map (inflateTree f)) (liftSplit f firstTarget) ∧
    Unanimous (profile.map (inflateTree f)) (liftSplit f secondTarget) ∧
    ¬ Compatible (liftSplit f firstTarget) (liftSplit f secondTarget) := by
  exact StrictSupernetwork.arbitrary_block_counterexample f hs

theorem four_cell_coverage_suffices {α : Type*} [DecidableEq α] (U : Finset α) (P : List (InputTree α))
    (hcover : FourCellCoverage U P)
    (htrees : ∀ T ∈ P, TreeEncoding T)
    (p q : Split α) (hvp : ValidSplit p) (hfp : FullOn U p)
    (hvq : ValidSplit q) (hfq : FullOn U q)
    (hsp : Unanimous P p) (hsq : Unanimous P q) : Compatible p q := by
  exact StrictSupernetwork.four_cell_coverage_suffices U P hcover htrees p q hvp hfp hvq hfq hsp hsq

end StrictSupernetworkChallenge
