module

public import StrictSupernetwork

@[expose] public section

namespace StrictSupernetworkChallenge
open StrictSupernetwork
open scoped Classical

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

theorem trace_persistence {α : Type*} [DecidableEq α] (U : Finset α) (s : List (Split α))
    (ms : List (Move α))
    (w : Within U s) (h : ValidTrace s ms) : Within U (runTrace s ms) ∧
    ∀ p, Contains s p → FullOn U p → Contains (runTrace s ms) p := by
  exact StrictSupernetwork.trace_persistence U s ms w h

theorem stationary_full {α : Type*} [DecidableEq α] (U : Finset α) (s : List (Split α))
    (h : ∀ p ∈ s, ValidSplit p ∧ FullOn U p) : AtRest s := by
  exact StrictSupernetwork.stationary_full U s h

theorem move_progress {α : Type*} [DecidableEq α] (U : Finset α) (s : List (Split α)) (m : Move α)
    (w : Within U s) (h : LegalMove s m) : deficit U (applyMove s m) < deficit U s := by
  exact StrictSupernetwork.move_progress U s m w h

theorem trace_bound {α : Type*} [DecidableEq α] (U : Finset α) (s : List (Split α)) (ms : List (Move α))
    (w : Within U s) (h : ValidTrace s ms) :
    ms.length + deficit U (runTrace s ms) ≤ deficit U s := by
  exact StrictSupernetwork.trace_bound U s ms w h

theorem finish_after {α : Type*} [DecidableEq α] (U : Finset α) (s : List (Split α)) (w : Within U s) :
    ∃ ms, ValidTrace s ms ∧ AtRest (runTrace s ms) ∧
      ms.length + deficit U (runTrace s ms) ≤ deficit U s := by
  exact StrictSupernetwork.finish_after U s w

theorem crossing_internal {α : Type*} {p q : Split α} (hq : ValidSplit q)
    (h : ¬ Compatible p q) : Internal p := by
  exact StrictSupernetwork.crossing_internal hq h

theorem raw_internal {α : Type*} {p q : Split α} [DecidableEq α] (hp : ValidSplit p) (hq : ValidSplit q)
    (hz : RawZ p q) :
    (Internal (zFirst p q) ↔ Internal p) ∧
    (Internal (zSecond p q) ↔ Internal q) ∧
    (Internal q ∨ zFirst p q = p) ∧ (Internal p ∨ zSecond p q = q) := by
  exact StrictSupernetwork.raw_internal hp hq hz

theorem internal_step {α : Type*} {s : List (Split α)} {m : Move α} [DecidableEq α] (h : LegalMove s m) :
    Internal m.p ∧ Internal m.q ∨
    ∀ p, Internal p → (Contains (applyMove s m) p ↔ Contains s p) := by
  exact StrictSupernetwork.LegalMove.internal h

theorem small_internal_static {α : Type*} [DecidableEq α] (U : Finset α) (s : List (Split α))
    (ms : List (Move α))
    (hu : U.card ≤ 4) (w : Within U s) (h : ValidTrace s ms) (p : Split α) (i : Internal p) :
    Contains (runTrace s ms) p ↔ Contains s p := by
  exact StrictSupernetwork.small_internal_static U s ms hu w h p i

theorem four_taxa {α : Type*} [DecidableEq α] (U : Finset α) (P : List (InputTree α)) (s : List (Split α))
    (ms : List (Move α)) (hu : U.card ≤ 4) (ht : ValidProfile U P)
    (hs : InitialEncoding P s) (hm : ValidTrace s ms)
    (p q : Split α) (vq : ValidSplit q)
    (hp : OutputOccurs U (runTrace s ms) p) (fq : FullOn U q)
    (hq : Unanimous P q) : Compatible p q := by
  exact StrictSupernetwork.four_taxa U P s ms hu ht hs hm p q vq hp fq hq

theorem frozen {α : Type*} [DecidableEq α] (U : Finset α) (s : List (Split α)) (ms : List (Move α))
    (w : Within U s) (h : ValidTrace s ms)
    (f : ∀ p ∈ s, Internal p → FullOn U p) :
    ∀ p, Internal p → (Contains (runTrace s ms) p ↔ Contains s p) := by
  exact StrictSupernetwork.frozen U s ms w h f

theorem internal_choices :
    (∀ p ∈ initial, Internal p → p ∈ coreQuartets ∧ flip p ∈ coreQuartets) ∧
    (∀ p ∈ coreQuartets, ∀ q ∈ coreQuartets, RawZ p q →
      SameSplit (zFirst p q) firstTarget ∨ SameSplit (zFirst p q) secondTarget ∨
      SameSplit (zSecond p q) firstTarget ∨ SameSplit (zSecond p q) secondTarget) := by
  exact StrictSupernetwork.internal_choices

theorem two_full : FullOn «universe» firstTarget ∧ FullOn «universe» secondTarget ∧
    Internal firstTarget ∧ Internal secondTarget := by
  exact StrictSupernetwork.two_full

theorem classify_unanimous (p : Split Taxon) (vp : ValidSplit p) (fp : FullOn «universe» p)
    (u : Unanimous profile p) (i : Internal p) :
    SameSplit p firstTarget ∨ SameSplit p secondTarget := by
  exact StrictSupernetwork.classify_unanimous p vp fp u i

theorem universal_pendants (s : List (Split Taxon)) :
    ∀ x : Taxon, StrictOccurs «universe» profile s ({x},«universe».erase x) ∧
      StrictOccurs «universe» profile s («universe».erase x,{x}) := by
  exact StrictSupernetwork.universal_pendants s

theorem terminal_choice (s : List (Split Taxon)) (ms : List (Move Taxon))
    (hs : InitialEncoding profile s) (h : ValidTrace s ms) (a : AtRest (runTrace s ms)) :
    StrictOccurs «universe» profile (runTrace s ms) firstTarget ∨
    StrictOccurs «universe» profile (runTrace s ms) secondTarget := by
  exact StrictSupernetwork.terminal_choice s ms hs h a

theorem profile_outputs (s : List (Split Taxon)) (ms : List (Move Taxon))
    (hs : InitialEncoding profile s) (h : ValidTrace s ms) (p : Split Taxon)
    (i : Internal p) :
    StrictOccurs «universe» profile (runTrace s ms) p ↔
      (SameSplit p firstTarget ∧ Contains (runTrace s ms) firstTarget) ∨
      (SameSplit p secondTarget ∧ Contains (runTrace s ms) secondTarget) := by
  exact StrictSupernetwork.profile_outputs s ms hs h p i

theorem all_choices :
    (∃ ms, ValidTrace initial ms ∧ AtRest (runTrace initial ms) ∧
      singleChoice (runTrace initial ms) firstTarget secondTarget) ∧
    (∃ ms, ValidTrace initial ms ∧ AtRest (runTrace initial ms) ∧
      singleChoice (runTrace initial ms) secondTarget firstTarget) ∧
    ValidTrace initial witnessTrace ∧ AtRest terminal ∧ runTrace initial witnessTrace = terminal ∧
      StrictOccurs «universe» profile terminal firstTarget ∧
      StrictOccurs «universe» profile terminal secondTarget := by
  exact StrictSupernetwork.all_choices

theorem inflate_tree_encoding {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] (f : α → β)
    (hs : Function.Surjective f)
    (T : InputTree β) (ht : TreeEncoding T) (hn : NoSingletonDomain T) :
    TreeEncoding (inflateTree f T) := by
  exact StrictSupernetwork.inflate_tree_encoding f hs T ht hn

theorem inflate_support {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] (f : α → β)
    (hs : Function.Surjective f)
    (T : InputTree β) (p : Split β) (h : Supported T p) :
    Supported (inflateTree f T) (liftSplit f p) := by
  exact StrictSupernetwork.inflate_support f hs T p h

theorem lift_initial {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] (f : α → β)
    (hs : Function.Surjective f)
    (P : List (InputTree β)) (s : List (Split β)) (hu : UniqueSlots s)
    (hi : InitialEncoding P s) :
    ∃ tail, UniqueSlots (s.map (liftSplit f) ++ tail) ∧
      InitialEncoding (P.map (inflateTree f)) (s.map (liftSplit f) ++ tail) := by
  exact StrictSupernetwork.lift_initial f hs P s hu hi

theorem lift_trace {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] (f : α → β)
    (hs : Function.Surjective f) (s : List (Split β))
    (tail : List (Split α)) (ms : List (Move β)) (hm : ValidTrace s ms) :
    ValidTrace (s.map (liftSplit f) ++ tail) (ms.map (liftMove f)) ∧
    runTrace (s.map (liftSplit f) ++ tail) (ms.map (liftMove f)) =
      (runTrace s ms).map (liftSplit f) ++ tail := by
  exact StrictSupernetwork.lift_trace f hs s tail ms hm

theorem inflated_run {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] (f : α → β)
    (hs : Function.Surjective f) (U : Finset β)
    (P : List (InputTree β)) (s : List (Split β)) (ms : List (Move β))
    (hp : ValidProfile U P) (hn : ∀ T ∈ P, NoSingletonDomain T)
    (hu : UniqueSlots s) (hi : InitialEncoding P s) (hm : ValidTrace s ms) :
    ValidProfile (liftSet f U) (P.map (inflateTree f)) ∧
    ∃ tail rest,
      let a := s.map (liftSplit f) ++ tail
      let b := ms.map (liftMove f) ++ rest
      UniqueSlots a ∧ InitialEncoding (P.map (inflateTree f)) a ∧ ValidTrace a b ∧
      AtRest (runTrace a b) ∧
      ∀ p, Contains (runTrace s ms) p → FullOn U p → Unanimous P p →
        StrictOccurs (liftSet f U) (P.map (inflateTree f)) (runTrace a b) (liftSplit f p) := by
  exact StrictSupernetwork.inflated_run f hs U P s ms hp hn hu hi hm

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

theorem quartet_inflation {α : Type*} [DecidableEq α] [Fintype α] (f : α → Taxon)
    (hs : Function.Surjective f) :
    ValidProfile (liftSet f «universe») (profile.map (inflateTree f)) ∧
    ∃ tail rest,
      let a := initial.map (liftSplit f) ++ tail
      let b := witnessTrace.map (liftMove f) ++ rest
      UniqueSlots a ∧ InitialEncoding (profile.map (inflateTree f)) a ∧ ValidTrace a b ∧
      AtRest (runTrace a b) ∧
      StrictOccurs (liftSet f «universe») (profile.map (inflateTree f)) (runTrace a b)
        (liftSplit f firstTarget) ∧
      StrictOccurs (liftSet f «universe») (profile.map (inflateTree f)) (runTrace a b)
        (liftSplit f secondTarget) ∧
      ¬ Compatible (liftSplit f firstTarget) (liftSplit f secondTarget) := by
  exact StrictSupernetwork.quartet_inflation f hs

theorem large_sides {α : Type*} [DecidableEq α] [Fintype α] (f : α → Taxon) (k : ℕ)
    (h : ∀ i, k ≤ (liftSet f {i}).card) (p : Split Taxon)
    (hp : p = firstTarget ∨ p = secondTarget)
    (T : InputTree α) (ht : T ∈ profile.map (inflateTree f)) :
    k ≤ (restrict (liftSplit f p) T.taxa).1.card ∧
    k ≤ (restrict (liftSplit f p) T.taxa).2.card := by
  exact StrictSupernetwork.large_sides f k h p hp T ht

theorem four_cell_coverage_suffices {α : Type*} [DecidableEq α] (U : Finset α) (P : List (InputTree α))
    (hcover : FourCellCoverage U P)
    (htrees : ∀ T ∈ P, TreeEncoding T)
    (p q : Split α) (hvp : ValidSplit p) (hfp : FullOn U p)
    (hvq : ValidSplit q) (hfq : FullOn U q)
    (hsp : Unanimous P p) (hsq : Unanimous P q) : Compatible p q := by
  exact StrictSupernetwork.four_cell_coverage_suffices U P hcover htrees p q hvp hfp hvq hfq hsp hsq

theorem local_encoding {α : Type*} [DecidableEq α] (U : Finset α) (p q : Split α) (T : InputTree α)
    (hT : NoSingletonDomain T) (b : T.taxa ⊆ U) (fp : FullOn U p) (fq : FullOn U q)
    (h : Compatible (restrict p T.taxa) (restrict q T.taxa)) :
    TreeEncoding (localTree p q T) := by
  exact StrictSupernetwork.local_encoding U p q T hT b fp fq h

theorem exact_coverage {α : Type*} [DecidableEq α] (U : Finset α) (P : List (InputTree α))
    (hP : ∀ T ∈ P, NoSingletonDomain T ∧ T.taxa ⊆ U) :
    FourCellCoverage U P ↔ FilterGuarantee U P := by
  exact StrictSupernetwork.exact_coverage U P hP

theorem display_rule {α : Type*} [DecidableEq α] (T : InputTree α) (ht : TreeEncoding T) (p q : Split α)
    (hp : Displays T p) (hq : Displays T q) (hz : RawZ p q) :
    Displays T (zFirst p q) ∧ Displays T (zSecond p q) := by
  exact StrictSupernetwork.display_rule T ht p q hp hq hz

theorem display_trace {α : Type*} [DecidableEq α] (T : InputTree α) (ht : TreeEncoding T)
    (s : List (Split α))
    (ms : List (Move α)) (hs : ∀ p, Contains s p → Displays T p) (hm : ValidTrace s ms) :
    ∀ p, Contains (runTrace s ms) p → Displays T p := by
  exact StrictSupernetwork.display_trace T ht s ms hs hm

theorem common_tree {α : Type*} [DecidableEq α] (T : InputTree α) (ht : TreeEncoding T)
    (P : List (InputTree α))
    (s : List (Split α)) (ms : List (Move α))
    (hd : ∀ t ∈ P, ∀ p, Occurs t p → Displays T p)
    (hi : InitialEncoding P s) (hm : ValidTrace s ms)
    (p : Split α) (hp : OutputOccurs T.taxa (runTrace s ms) p) : Occurs T p := by
  exact StrictSupernetwork.common_tree T ht P s ms hd hi hm p hp

end StrictSupernetworkChallenge
