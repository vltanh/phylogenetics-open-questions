module

public import StrandFibres.Trio
public import StrandFibres.Score

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace StrandFibresChallenge
open StrandFibres
open Finset
open scoped Classical Topology

theorem observation_invariant {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (t : ℝ) (M : Model ι) (hd : 1 - 2 * t ≠ 0)
    (hn : ∀ i, numerator σ t M.root i ≠ 0) :
    ∀ j k, observation (perturb σ t M) j k = observation M j k := by
  exact StrandFibres.observation_invariant σ hσ t M hd hn

theorem perturb_interior {ι : Type*} [Fintype ι]
    (c σ : Equiv.Perm ι)
    (hσ : Function.Involutive σ) (hcomm : ∀ i, σ (c i) = c (σ i))
    (M : Model ι) (hM : Interior c M) (hcompat : RatioCompatible c σ M.root)
    (m t : ℝ) (hb : InteriorBudget M m) (ht : SmallParameter m t) :
    Interior c (perturb σ t M) ∧
      ∀ j k, observation (perturb σ t M) j k = observation M j k := by
  exact StrandFibres.perturb_interior c σ hσ hcomm M hM hcompat m t hb ht

theorem perturb_not_relabelled {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι)
    (hσ : Function.Involutive σ) (hmoved : ∃ i, σ i ≠ i)
    (M : Model ι) (hA : RowIndependent M.left)
    (s t : ℝ) (hs : s < 1 / 4) (ht : t < 1 / 4) (hne : s ≠ t) :
    ¬ Relabelled (perturb σ t M) (perturb σ s M) := by
  exact StrandFibres.perturb_not_relabelled σ hσ hmoved M hA s t hs ht hne

theorem perturb_tendsto {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (M : Model ι)
    (hp : ∀ i, M.root i ≠ 0) :
    (∀ i, Filter.Tendsto (fun t : ℝ => (perturb σ t M).root i)
      (𝓝 0) (𝓝 (M.root i))) ∧
    (∀ i j, Filter.Tendsto (fun t : ℝ => (perturb σ t M).left i j)
      (𝓝 0) (𝓝 (M.left i j))) ∧
    (∀ i j, Filter.Tendsto (fun t : ℝ => (perturb σ t M).right i j)
      (𝓝 0) (𝓝 (M.right i j))) := by
  exact StrandFibres.perturb_tendsto σ M hp

theorem extended_observation_invariant {ι : Type*} [Fintype ι]
    {α β : Type*}
    (σ : Equiv.Perm ι) (hσ : Function.Involutive σ)
    (t : ℝ) (M : Model ι) (hd : 1 - 2 * t ≠ 0)
    (hn : ∀ i, numerator σ t M.root i ≠ 0)
    (K : ι → α → ℝ) (L : ι → β → ℝ) :
    ∀ x y, extendedObservation (perturb σ t M) K L x y =
      extendedObservation M K L x y := by
  exact StrandFibres.extended_observation_invariant σ hσ t M hd hn K L

theorem collision_iff_not_asymmetric (p : DNA → ℝ) (hp : ∀ i, 0 < p i) :
    Collision p ↔ ¬ CompositionallyAsymmetric p := by
  exact StrandFibres.collision_iff_not_asymmetric p hp

theorem collision_involution (p : DNA → ℝ) (hc : Collision p) :
    ∃ σ : Equiv.Perm DNA,
      Function.Involutive σ ∧ (∀ i, σ (complement i) = complement (σ i)) ∧
      RatioCompatible complement σ p ∧ (∃ i, σ i ≠ i) := by
  exact StrandFibres.collision_involution p hc

theorem dna_simple (p : DNA → ℝ) (hp : ∀ i, 0 < p i) :
    CompositionallyAsymmetric p ↔ Simple complement p := by
  exact StrandFibres.dna_simple p hp

theorem exceptional_family (M : Model DNA) (hM : Interior complement M)
    (hc : Collision M.root) :
    ∃ (σ : Equiv.Perm DNA) (m : ℝ),
      Function.Involutive σ ∧ InteriorBudget M m ∧
      (∀ t, SmallParameter m t →
        Interior complement (perturb σ t M) ∧
          ∀ j k, observation (perturb σ t M) j k = observation M j k) ∧
      (∀ s t, SmallParameter m s → SmallParameter m t → s ≠ t →
        ¬ Relabelled (perturb σ t M) (perturb σ s M)) ∧
      (∀ t, SmallParameter m t → ¬ Relabelled (perturb σ t M) M) ∧
      (∀ η, 0 < η → ∃ t, SmallParameter m t ∧ t < η) := by
  exact StrandFibres.exceptional_family M hM hc

theorem flow_separated {ι : Type*} [Fintype ι]
    {A : Table ι} (hA : RowIndependent A) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) : Separated p A := by
  exact StrandFibres.flow_separated hA p hp

theorem identify_views {ι R : Type*} [Fintype ι]
    (p q : ι → ℝ) (w v : R → ι → ℝ)
    (A B D E : Table ι) (hq : ∀ i, 0 < q i) (hw : Separated p w)
    (hA : Normal A) (hB : Regular B) (hD : Regular D) (hE : Normal E)
    (h : joint p A B = joint q D E)
    (he : ∀ r, joint (w r) A B = joint (v r) D E) :
    ∃ ρ : Equiv.Perm ι, (∀ i, p i = q (ρ i)) ∧
      (∀ r i, w r i = v r (ρ i)) ∧ Aligned A D ρ ∧ Aligned B E ρ := by
  exact StrandFibres.identify_views p q w v A B D E hq hw hA hB hD hE h he

theorem identify_pair {ι : Type*} [Fintype ι]
    (c : Equiv.Perm ι) (p q : ι → ℝ) (A B D E : Table ι)
    (hq : ∀ i, 0 < q i) (hs : Simple c p)
    (hA : Normal A) (hB : Regular B) (hD : Regular D) (hE : Normal E)
    (a : SymmetricUnder c A) (b : SymmetricUnder c B)
    (d : SymmetricUnder c D) (e : SymmetricUnder c E)
    (h : joint p A B = joint q D E) :
    ∃ ρ : Equiv.Perm ι, Supports c p q ρ ∧ Aligned A D ρ ∧ Aligned B E ρ := by
  exact StrandFibres.identify_pair c p q A B D E hq hs hA hB hD hE a b d e h

theorem interior_criterion (M : Model DNA) (hM : Interior complement M) :
    (∀ N, Interior complement N → observation M = observation N → Relabelled M N) ↔
      CompositionallyAsymmetric M.root := by
  exact StrandFibres.interior_criterion M hM

theorem neutral {ι : Type*} [Fintype ι]
    (c : Equiv.Perm ι) :
    Regular (identityTable ι) ∧ SymmetricUnder c (identityTable ι) := by
  exact StrandFibres.neutral c

theorem channel_product {ι : Type*} [Fintype ι]
    (c : Equiv.Perm ι) (A B : Table ι)
    (ha : Regular A) (hb : Regular B) (sa : SymmetricUnder c A) (sb : SymmetricUnder c B) :
    Regular (serial A B) ∧ SymmetricUnder c (serial A B) := by
  exact StrandFibres.channel_product c A B ha hb sa sb

theorem mixing_serial {ι : Type*} [Fintype ι]
    (A B : Table ι) (hA : Regular A) (hB : Regular B)
    (hm : Mixing A) : Mixing (serial A B) := by
  exact StrandFibres.mixing_serial A B hA hB hm

theorem intensity_difference {ι : Type*} [Fintype ι]
    (c : Equiv.Perm ι) (A : Table ι)
    (hn : Normal A) (hs : SymmetricUnder c A) (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (he : flow p A = q) :
    intensity c p - intensity c q =
    ∑ i, ∑ j, p (c i) * A i j * (p i / p (c i) - q j / q (c j)) ^ 2 := by
  exact StrandFibres.intensity_difference c A hn hs p q hp hq he

theorem intensity_strict {ι : Type*} [Fintype ι]
    (c : Equiv.Perm ι) (A : Table ι)
    (hA : Regular A) (hs : SymmetricUnder c A) (hm : Mixing A) (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (he : flow p A = q) (hsim : Simple c p) :
    intensity c q < intensity c p := by
  exact StrandFibres.intensity_strict c A hA hs hm p q hp hq he hsim

theorem solve_contrast {ι : Type*} [Fintype ι]
    (c : Equiv.Perm ι) (p : ι → ℝ) (A B : Table ι)
    (hp : ∀ i, 0 < p i) (ha : Regular A) (hb : Regular B)
    (sa : SymmetricUnder c A) (sb : SymmetricUnder c B) :
    (∃! v, contrastSystem c (joint p A B) v) ∧
      ∀ v, contrastSystem c (joint p A B) v → observedScore (joint p A B) v = intensity c p := by
  exact StrandFibres.solve_contrast c p A B hp ha hb sa sb

theorem score_maximum {X ι : Type*} [Nonempty X] [Fintype ι]
    (c : Equiv.Perm ι) (T : Process X ι) (hT : Admissible c T)
    (x y : X) (hxy : x ≠ y) :
    (∃! v, contrastSystem c (pairLaw T x y) v) ∧
    ∀ v, contrastSystem c (pairLaw T x y) v →
      observedScore (pairLaw T x y) v ≤ intensity c T.prior ∧
      (observedScore (pairLaw T x y) v = intensity c T.prior ↔
        T.shape.common x y = Set.univ) := by
  exact StrandFibres.score_maximum c T hT x y hxy

theorem root_resolution {X ι : Type*} [Nonempty X] [Fintype ι]
    (c : Equiv.Perm ι) (T U : Process X ι)
    (hT : Admissible c T) (hU : Admissible c U)
    (h : ∀ x y, x ≠ y → pairLaw T x y = pairLaw U x y) :
    (∀ x y, T.shape.common x y = Set.univ ↔ U.shape.common x y = Set.univ) ∧
      ∃ ρ : Equiv.Perm ι, Supports c T.prior U.prior ρ ∧
        ∀ x, Aligned (down T {x}) (down U {x}) ρ := by
  exact StrandFibres.root_resolution c T U hT hU h

theorem resolve_branches {X ι : Type*} [Nonempty X] [Fintype ι]
    (c : Equiv.Perm ι) (T U : Process X ι) (Z : Evidence X ι)
    (hT : Admissible c T) (hU : Admissible c U) (gT : Generates T Z) (gU : Generates U Z) :
    ∃ ρ : Equiv.Perm ι, Supports c T.prior U.prior ρ ∧
      (∀ x, Aligned (down T {x}) (down U {x}) ρ) ∧
      ∀ x y, x ≠ y → ∃ τ : Equiv.Perm ι,
        Correspond (down T (T.shape.common x y)) (down U (U.shape.common x y)) ρ τ := by
  exact StrandFibres.resolve_branches c T U Z hT hU gT gU

theorem pair_clade {X : Type*}
    (G : Canopy X) (x y z : X) :
    z ∈ G.common x y ↔ G.common x y = G.common x z ∨ G.common x y = G.common y z := by
  exact StrandFibres.pair_clade G x y z

theorem recover_topology {X ι : Type*} [Nonempty X] [Fintype ι]
    (c : Equiv.Perm ι) (T U : Process X ι) (Z : Evidence X ι)
    (hT : Admissible c T) (hU : Admissible c U) (gT : Generates T Z) (gU : Generates U Z) :
    SameTopology T U := by
  exact StrandFibres.recover_topology c T U Z hT hU gT gU

theorem recover_channels {X ι : Type*} [Nonempty X] [Fintype ι]
    (c : Equiv.Perm ι) (T U : Process X ι) (Z : Evidence X ι)
    (hT : Admissible c T) (hU : Admissible c U) (gT : Generates T Z) (gU : Generates U Z) :
    SameTopology T U ∧ ∃ ρ, Labelling T U ρ := by
  exact StrandFibres.recover_channels c T U Z hT hU gT gU

theorem labels_commute {X ι : Type*} [Fintype ι]
    (c : Equiv.Perm ι) (T U : Process X ι)
    (hT : Admissible c T) (hU : Admissible c U)
    (ρ : Set X → Equiv.Perm ι) (he : SameTopology T U) (h : Labelling T U ρ)
    (C : Set X) (hc : Node T.shape C) (i : ι) :
    ρ C (c i) = c (ρ C i) := by
  exact StrandFibres.labels_commute c T U hT hU ρ he h C hc i

theorem dlc_order {ι : Type*}
    (A : Table ι) (σ : Equiv.Perm ι) (hA : DiagonallyLargest A)
    (hs : DiagonallyLargest (fun i => A (σ i))) : σ = Equiv.refl ι := by
  exact StrandFibres.dlc_order A σ hA hs

theorem identify_order {X ι : Type*} [Nonempty X] [Fintype ι]
    (T U : Process X ι) (ρ : Set X → Equiv.Perm ι)
    (probe : Set X → Set X → Prop) (classOf : Set X → Set X → Table ι → Prop)
    (he : SameTopology T U) (h : Labelling T U ρ)
    (oT : Ordered T probe classOf) (oU : Ordered U probe classOf) :
    Identical T U := by
  exact StrandFibres.identify_order T U ρ probe classOf he h oT oU

theorem rooted_identification {X ι : Type*} [Nonempty X] [Fintype ι]
    (c : Equiv.Perm ι) (T U : Process X ι) (Z : Evidence X ι)
    (probe : Set X → Set X → Prop) (classOf : Set X → Set X → Table ι → Prop)
    (hT : Admissible c T) (hU : Admissible c U) (gT : Generates T Z) (gU : Generates U Z)
    (oT : Ordered T probe classOf) (oU : Ordered U probe classOf) :
    Identical T U := by
  exact StrandFibres.rooted_identification c T U Z probe classOf hT hU gT gU oT oU

theorem edge_witness :
    Probability initialDNA ∧ CompositionallyAsymmetric initialDNA ∧
    Simple complement initialDNA ∧ Regular edgeDNA ∧
    (∀ i j, 0 < edgeDNA i j) ∧ Mixing edgeDNA ∧ SymmetricUnder complement edgeDNA ∧
    DiagonallyLargest edgeDNA ∧ Collision (flow initialDNA edgeDNA) ∧
    ¬ CompositionallyAsymmetric (flow initialDNA edgeDNA) := by
  exact StrandFibres.edge_witness

theorem strict_example :
    ∃ G : Canopy Taxa, G.common = trioCommon ∧ Node G cherry ∧ Branch G cherry ∧
      Admissible complement (trioProcess G) ∧
      Ordered (trioProcess G) trioProbes (fun _ _ => DiagonallyLargest) ∧
      ¬ CompositionallyAsymmetric (marginal (trioProcess G) cherry) ∧
      Generates (trioProcess G) (trioData G) ∧
      ∀ U, Admissible complement U → Ordered U trioProbes (fun _ _ => DiagonallyLargest) →
        Generates U (trioData G) → Identical (trioProcess G) U := by
  exact StrandFibres.strict_example

end StrandFibresChallenge
