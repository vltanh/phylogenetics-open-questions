module

public import BoundaryTrees

set_option autoImplicit false

@[expose] public section

namespace BoundaryTreesChallenge
open BoundaryTrees Finset

theorem invert {X : Type} [Fintype X] [DecidableEq X] (U : Signal X) (g : X → Character) :
    (∑ r, kernel r g * walsh U r) = U g := by
  exact Proof.invert U g

theorem signal {X : Type} [Fintype X] [DecidableEq X] (U V : Signal X)
    (u : healthy U) (v : healthy V) :
    U = V ↔ ∀ r ≠ 0, index U r = index V r := by
  exact Proof.signal U V u v

theorem powers {X : Type} [Fintype X] [DecidableEq X]
    (U V : Signal X) (u : healthy U) (v : healthy V)
    (r : X → Character) (s : Finset X) (h : Character) :
    (index U r = index V r ↔ powerIndex U r = powerIndex V r) ∧
    splitSpectrum U s h ^ Fintype.card (X → Character) = powerSplit U s h := by
  exact Proof.powers U V u v r s h

theorem extract {X : Type} [Fintype X] [DecidableEq X] (U : Signal X)
    (u : healthy U) (S : Finset (Finset X)) (a : Finset X → Spectrum) (ha : trimmed S a)
    (s : Finset X) (es : s.Nonempty) (h : Character) :
    splitSpectrum (extend U S a) s h = splitSpectrum U s h * a s h := by
  exact Proof.extract U u S a ha s es h

theorem contrast {X : Type} [Fintype X] [DecidableEq X] (U V : Signal X)
    (u : healthy U) (v : healthy V) (S T : Finset (Finset X)) (a b : Finset X → Spectrum)
    (ha : trimmed S a) (hb : trimmed T b) :
    extend U S a = extend V T b ↔ agrees (S ∪ T) U V ∧
    ∀ s ∈ S ∪ T, ∀ h, a s h = correction U V s h * b s h := by
  exact Proof.contrast U V u v S T a b ha hb

theorem scale (D : Law) (r : Spectrum) (p : positiveNormalized r) :
    (∃ f g : Spectrum, D.accepts f ∧ D.accepts g ∧ ∀ h, f h = r h * g h) ↔
      modelEqualities D.model r := by
  exact Proof.scale D r p

theorem meeting {X : Type} [DecidableEq X] (D : Law) (S T : Finset (Finset X))
    (s : Finset X) (z : s ∈ S ∪ T) (r : Spectrum) (p : positiveNormalized r) :
    (∃ f g : Spectrum, D.admits S s f ∧ D.admits T s g ∧ ∀ h, f h = r h * g h) ↔
    D.meet S T s r := by
  exact Proof.meeting D S T s z r p

theorem fits {X : Type} [Fintype X] [DecidableEq X] (D : Law) (S T : Finset (Finset X))
    (proper : ∀ s ∈ S, s.Nonempty) (proper' : ∀ s ∈ T, s.Nonempty)
    (U V : Signal X) (u : healthy U) (v : healthy V) :
    (D.slice S U ∩ D.slice T V).Nonempty ↔ D.fit S T U V := by
  exact Proof.fits D S T proper proper' U V u v

theorem slices {X : Type} [Fintype X] [DecidableEq X] (D : Law) (S T : Finset (Finset X))
    (proper : ∀ s ∈ S, s.Nonempty) (proper' : ∀ s ∈ T, s.Nonempty)
    (U V : Signal X) (u : healthy U) (v : healthy V) :
    D.slice S U ∩ D.slice T V = D.joint S T U V := by
  exact Proof.slices D S T proper proper' U V u v

theorem bridge {X : Type} [Fintype X] [DecidableEq X] (D : Law) (S : Finset (Finset X))
    (proper : ∀ s ∈ S, s.Nonempty) (U Q : Signal X) (u : healthy U) (q : healthy Q) :
    Q ∈ D.slice S U ↔ agrees S U Q ∧ ∀ s ∈ S, D.accepts (correction U Q s) := by
  exact Proof.bridge D S proper U Q u q

theorem factors (m : Model) (r : Spectrum) (p : positiveNormalized r)
    (e : modelEqualities m r) :
    greatestPair m true r (peak r) (peak (inverse r)) ∧
    ∀ a b, splitPair m true r a b ↔
      ∃! c, allowed m true c ∧ a = peak r * c ∧ b = peak (inverse r) * c := by
  exact Proof.factors m r p e

theorem jc_peak (r : Spectrum) (p : positiveNormalized r) (e : modelEqualities .JC r) :
    greatestPair .JC false r (cap r) (cap (inverse r)) := by
  exact Proof.jc_peak r p e

theorem k2_peak (r : Spectrum) (p : positiveNormalized r) (e : modelEqualities .K2P r) :
    greatestPair .K2P false r (r * kimuraTop r) (kimuraTop r) := by
  exact Proof.k2_peak r p e

theorem k3_peak (r : Spectrum) (p : positiveNormalized r) :
    (∃ a b, greatestPair .K3P false r a b) ↔
      allowed .K3P false r ∨ allowed .K3P false (inverse r) := by
  exact Proof.k3_peak r p

theorem greatest {X : Type} [Fintype X] [DecidableEq X] (D : Law)
    (e : D.strict = false) (S T : Finset (Finset X))
    (proper : ∀ s ∈ S, s.Nonempty) (proper' : ∀ s ∈ T, s.Nonempty)
    (U V : Signal X) (u : healthy U) (v : healthy V) :
    (∃ Q, IsGreatest (D.slice S U ∩ D.slice T V) Q) ↔
      D.fit S T U V ∧ (D.ctmc = false → D.model = .K3P → ∀ s ∈ S ∩ T,
        allowed .K3P false (correction U V s) ∨
        allowed .K3P false (inverse (correction U V s))) := by
  exact Proof.greatest D e S T proper proper' U V u v

theorem noise {X : Type} [Fintype X] [DecidableEq X] (D : Law)
    (e : D.strict = false) (c : D.ctmc = true) (S T : Finset (Finset X))
    (proper : ∀ s ∈ S, s.Nonempty) (proper' : ∀ s ∈ T, s.Nonempty)
    (U V : Signal X) (u : healthy U) (v : healthy V) (fit : D.fit S T U V) :
    ∃ Q, IsGreatest (D.slice S U ∩ D.slice T V) Q ∧
      ∀ W, W ∈ D.slice S U ∩ D.slice T V ↔
        ∃! l, D.channels (S ∩ T) l ∧ W = extend Q (S ∩ T) l := by
  exact Proof.noise D e c S T proper proper' U V u v fit

theorem mix {X : Type} [Fintype X] (N : Network X) (c : N.Core)
    (a : Finset X → Spectrum) :
    N.mixture c a = extend (N.core c) N.free a := by
  exact Proof.mix N c a

theorem scores {X : Type} [Fintype X] [DecidableEq X] (N : Network X)
    (D : Law) (p : Bool) (c : N.Core) (v : N.valid D p c) (r : X → Character) :
    index (N.core c) r = N.score c r := by
  exact Proof.scores N D p c v r

theorem regions {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) :
    N.image D p ∩ M.image D p =
    {Q | ∃ c d, N.valid D p c ∧ M.valid D p d ∧
       D.fit N.free M.free (N.core c) (M.core d) ∧ Q ∈ D.joint N.free M.free (N.core c) (M.core d)} := by
  exact Proof.regions N M D p

theorem overlap {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) :
    (N.image D p ∩ M.image D p).Nonempty ↔
    ∃ c d, N.valid D p c ∧ M.valid D p d ∧ D.fit N.free M.free (N.core c) (M.core d) := by
  exact Proof.overlap N M D p

theorem explain {X : Type} [Fintype X] [DecidableEq X] (N : Network X)
    (D : Law) (p : Bool) (Q : Signal X) : Q ∈ N.image D p ↔ N.explains D p Q := by
  exact Proof.explain N D p Q

theorem new_points {X : Type} [Fintype X] [DecidableEq X] (N M : Network X)
    (D : Law) (p : Bool) (Q : Signal X) :
    Q ∈ N.additional M D p ↔
    N.explains D.boundary p Q ∧ M.explains D.boundary p Q ∧
    (¬N.explains D.interior p Q ∨ ¬M.explains D.interior p Q) := by
  exact Proof.new_points N M D p Q

theorem local_size {X : Type} (N : Network X) :
    N.profiles.card ≤ ∑ i, 4 ^ (N.block i).size := by
  exact Proof.local_size N

theorem compact {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) (c : N.Core) (d : M.Core)
    (u : N.valid D p c) (v : M.valid D p d) :
    D.fit N.free M.free (N.core c) (M.core d) ↔ N.passes M D c d := by
  exact Proof.compact N M D p c d u v

theorem intersects {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) :
    (N.image D p ∩ M.image D p).Nonempty ↔
    ∃ c d, N.valid D p c ∧ M.valid D p d ∧ N.passes M D c d := by
  exact Proof.intersects N M D p

theorem carry {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (m : N.separated) (n : M.separated)
    (D : Law) (p : Bool) (c : N.Core) (d : M.Core)
    (u : N.valid D p c) (v : M.valid D p d)
    (j : D.fit N.free M.free (N.core c) (M.core d))
    (r : X → Character) (z : diverse r) (i : Fin N.count) (h : (c i).score r ≠ 0) :
    ∃! k, carried (M.block k).port r ∧ (c i).score r = (d k).score r := by
  exact Proof.carry N M m n D p c d u v j r z i h

theorem classes {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (m : N.separated) (n : M.separated)
    (D : Law) (p : Bool) (c : N.Core) (d : M.Core)
    (u : N.valid D p c) (v : M.valid D p d)
    (k : D.fit N.free M.free (N.core c) (M.core d))
    (r : X → Character) (z : visible N c r) :
    ∃ i j, ∀ t, linked N c r t →
      carried (N.block i).port t ∧ carried (M.block j).port t ∧
      (c i).score t ≠ 0 ∧ (c i).score t = (d j).score t := by
  exact Proof.classes N M m n D p c d u v k r z

theorem blind {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) (c : N.Core) (d : M.Core)
    (u : N.valid D p c) (v : M.valid D p d) (a b : Finset X → Spectrum)
    (ha : D.channels N.free a) (hb : D.channels M.free b)
    (k : N.mixture c a = M.mixture d b) (s : Finset X) (h : s ∈ N.free \ M.free)
    (i : N.blind s) (j : M.blind s) : a s = identity := by
  exact Proof.blind N M D p c d u v a b ha hb k s h i j

theorem faces {X : Type} [Fintype X] [DecidableEq X] (N M : Network X)
    (D : Law) (p : Bool) (E F : Finset (Finset X))
    (e : E ⊆ N.free \ M.free) (f : F ⊆ M.free \ N.free)
    (h : ∀ s ∈ E ∪ F, N.blind s ∧ M.blind s) (z : D.strict = false) :
    N.image D p ∩ M.image D p = (N.prune E).image D p ∩ (M.prune F).image D p := by
  exact Proof.faces N M D p E F e f h z

theorem new_face {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) (s : Finset X)
    (h : s ∈ N.free \ M.free) (i : N.blind s) (j : M.blind s) :
    N.additional M D p = N.image D.boundary p ∩ M.image D.boundary p := by
  exact Proof.new_face N M D p s h i j

theorem tree_unique {X : Type} [Fintype X] [DecidableEq X] {anchor : X}
    (u v : WeightedTree X anchor) :
    (∀ g, treeFourier u g = treeFourier v g) ↔ u.spectrum = v.spectrum := by
  exact Proof.tree_unique u v

theorem supported_tree_comparison {X : Type} [Fintype X] [DecidableEq X]
    {anchor : X} (hn : 3 ≤ Fintype.card X) (u : WeightedTree X anchor)
    (t : TreeSplits X anchor) (model : Model) (ctmc : Bool) :
    (∃ v : WeightedTree X anchor, v.toTreeSplits = t ∧
      (∀ s ∈ v.sides, allowed model ctmc (v.spectrum s)) ∧
      ∀ labels : X → Character, treeFourier u labels = treeFourier v labels) ↔
    (∀ s ∈ u.sides, allowed model ctmc (u.spectrum s)) ∧
      (∀ s ∈ u.sides, u.spectrum s ≠ identity → s ∈ t.sides) := by
  exact Proof.supported_tree_comparison hn u t model ctmc

theorem target {X : Type} [Fintype X] [DecidableEq X] (D : Law) (anchor : X)
    (t : TreeSplits X anchor) (Q : Signal X) (q : healthy Q) :
    Q ∈ D.slice t.sides one ↔
    (∀ r, r ≠ 0 → outside t.sides r → index Q r = 0) ∧
    ∀ s ∈ t.sides, D.accepts (splitSpectrum Q s) := by
  exact Proof.target D anchor t Q q

theorem tree_intersection {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (D : Law) (h : D.strict = false) (u v : TreeSplits X o) :
    D.slice u.sides one ∩ D.slice v.sides one = D.slice (u.sides ∩ v.sides) one := by
  exact Proof.tree_intersection D h u v

theorem any_tree {X : Type} [Fintype X] [DecidableEq X] (z : 2 ≤ Fintype.card X)
    (D : Law) (h : D.strict = false) (o : X) (Q : Signal X) (q : healthy Q) :
    (∃ t : TreeSplits X o, Q ∈ D.slice t.sides one) ↔
    (∀ r, r ≠ 0 → outside univ r → index Q r = 0) ∧ laminar (supported Q) ∧
    ∀ s ∈ supported Q, o ∉ s ∧ D.accepts (splitSpectrum Q s) := by
  exact Proof.any_tree z D h o Q q

theorem triple {X : Type} [Fintype X] [DecidableEq X] (o : X) (D : Law) (Q : Signal X)
    (t : singleTree o D Q) (x y z : X) :
    star (fun g h u => Q (singletonLabel x g + singletonLabel y h + singletonLabel z u)) := by
  exact Proof.triple o D Q t x y z

theorem quartet {X : Type} [Fintype X] [DecidableEq X] (o : X) (D : Law) (Q : Signal X)
    (t : singleTree o D Q) (x y z w : X) (h : Character) : witnessed Q x y z w h := by
  exact Proof.quartet o D Q t x y z w h

theorem three_port_boundary (f A B : Spectrum)
    (hf : positiveNormalized f) (hbound : unitBounded f)
    (hA : ∀ h : Character, 0 < A h) (hB : ∀ h : Character, 0 < B h)
    (hweight : A 0 + B 0 = 1) :
    (∃ L R Z : Spectrum, starMatch f A B L R Z) ↔ localCriterion f A B := by
  exact Proof.three_port_boundary f A B hf hbound hA hB hweight

theorem three_port_connectors (f A B : Spectrum)
    (hf : positiveNormalized f) (hbound : unitBounded f)
    (hA : ∀ h : Character, 0 < A h) (hB : ∀ h : Character, 0 < B h)
    (hweight : A 0 + B 0 = 1) (hcase : localCriterion f A B) :
    starMatch f A B (leftConnector f A B) (rightConnector f A B) (hybridConnector f A B) ∧
      ∀ L R Z : Spectrum, starMatch f A B L R Z →
        L = leftConnector f A B ∧ R = rightConnector f A B ∧ Z = hybridConnector f A B := by
  exact Proof.three_port_connectors f A B hf hbound hA hB hweight hcase

theorem pendant (f A B l r z : Spectrum) (i : positiveNormalized l)
    (j : positiveNormalized r) (k : positiveNormalized z) :
    star (pendantTriple f A B l r z) ↔ ∃ L R Z, starMatch f A B L R Z := by
  exact Proof.pendant f A B l r z i j k

theorem two_nonidentity_backbone_obstruction (a b A B : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hA : 0 < A) (hB : 0 < B) :
    let q := quartetTotal a b A B
    let p := quartetProducts a b A B
    q - p.1 = A*b*(1-a^2) ∧ q - p.2.1 = B*a*(1-b^2) ∧
      q - p.2.2 = A*b*(1-a^2) + B*a*(1-b^2) ∧
      p.1 < q ∧ p.2.1 < q ∧ p.2.2 < q := by
  exact Proof.two_nonidentity_backbone_obstruction a b A B ha ha1 hb hb1 hA hB

theorem separation {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) : H.network.separated := by
  exact Proof.separation H

theorem translation {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D : Law) : H.image D = H.network.image D false := by
  exact Proof.translation H D

theorem isolate_cycle {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (i : Fin H.count) :
    ∃ L : X → Spectrum, (∀ x, positiveNormalized (L x)) ∧ ∀ g : X → Character,
      (∑ x, g x) = 0 → (H.cycle i).sparse g →
      H.signal c a g = (c i).core g * ∏ x, L x (g x) := by
  exact Proof.isolate_cycle H D c a h i

theorem local_test {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D T : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (i : Fin H.count) (m : singleTree o T (H.signal c a)) :
    localCriterion (c i).f (c i).A (c i).B := by
  exact Proof.local_test H D T c a h i m

theorem no_strict {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D T : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (z : D.strict = true) (i : Fin H.count) :
    ¬ singleTree o T (H.signal c a) := by
  exact Proof.no_strict H D T c a h z i

theorem reduces {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D T : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (m : singleTree o T (H.signal c a)) :
    ∃ k : H.Choice, ∀ i, (c i).reduced (k i) := by
  exact Proof.reduces H D T c a h m

theorem replace {X : Type} [Fintype X] [DecidableEq X] (C : BoundaryTrees.Cycle X) (D : Law)
    (b : CycleData C) (d : b.active D) (i : Fin C.n) (m : b.reduced i) (g : X → Character)
    (z : ∑ x, g x = 0) :
    b.core g = factor (C.left i) b.L g * factor (C.right i) b.R g * factor C.hub b.Z g := by
  exact Proof.replace C D b d i m g z

theorem assembly {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (k : H.Choice) (m : ∀ i, (c i).reduced (k i)) :
    ∃ T : TreeSplits X o, trimmed T.sides (H.joined c a k) ∧
      H.signal c a = extend one T.sides (H.joined c a k) := by
  exact Proof.assembly H D c a h k m

theorem specified {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D Q : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (T : TreeSplits X o) :
    H.signal c a ∈ Q.slice T.sides one ↔ ∃ k : H.Choice, (∀ i, (c i).reduced (k i)) ∧
    Q.channels T.sides (H.joined c a k) := by
  exact Proof.specified H D Q c a h T

theorem criterion {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D Q : Law) (z : Q.strict = false) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) :
    singleTree o Q (H.signal c a) ↔ ∃ k : H.Choice, (∀ i, (c i).reduced (k i)) ∧
    ∀ s, Q.accepts (H.joined c a k s) := by
  exact Proof.criterion H D Q z c a h

theorem lift {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D : Law) (d : D.strict = false) :
    D.slice H.base.sides one ⊆ H.image D := by
  exact Proof.lift H D d

theorem jc {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D : Law) (d : D.strict = false) (m : D.model = .JC) :
    H.image D ∩ {Q | singleTree o D Q} = D.slice H.base.sides one := by
  exact Proof.jc H D d m

theorem displayed {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (P : Set (Layout X o)) (F : Set (TreeSplits X o))
    (up : ∀ H ∈ P, ∃ T ∈ F, H.base.sides ⊆ T.sides)
    (full : ∀ T ∈ F, ∃ H ∈ P, H.base = T)
    (D : Law) (d : D.strict = false) (m : D.model = .JC) :
    {Q | ∃ H ∈ P, Q ∈ H.image D} ∩ {Q | singleTree o D Q} =
    {Q | ∃ T ∈ F, Q ∈ D.slice T.sides one} := by
  exact Proof.displayed P F up full D d m

theorem sunlet (D : Law) (z : D.strict = false) (m : D.model ≠ .JC) :
    let Q := exampleSignal sunData tips
    sunData.active D ∧ D.channels tips (halfOn tips) ∧ singleTree 4 D Q ∧
    (∀ s : Finset Taxon, s.Nonempty → splitSpectrum Q s =
      if s = lower ∨ s = upper then kim (1/2) 1
      else if s = ({0,1,2,3} : Finset Taxon) then kim (5/16) (1/4)
      else halfOn tips s) ∧
    (∀ T : Law, Q ∉ T.slice displayLeft one ∧ Q ∉ T.slice displayRight one) := by
  exact Proof.sunlet D z m

theorem non_tree (D : Law) (p : Bool) :
    firstNet.additional otherNet D p = commonNet.image D.boundary p ∧
    exampleSignal triData (insert around tips) ∈ firstNet.additional otherNet D p ∧
    ∀ T : Law, ¬singleTree 4 T (exampleSignal triData (insert around tips)) := by
  exact Proof.non_tree D p

end BoundaryTreesChallenge
