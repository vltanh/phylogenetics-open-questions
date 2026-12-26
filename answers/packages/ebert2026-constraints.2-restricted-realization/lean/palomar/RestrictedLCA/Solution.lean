module

public import RestrictedLCA.Main

set_option autoImplicit false

@[expose] public noncomputable section

open scoped Classical

namespace RestrictedLCAChallenge

open RestrictedLCA

/-- `thm:tree` Local comparison and merge rules agree. -/
theorem root_rules_iff {X B : Type} [DecidableEq B] (part : X → B)
    (p q : X × X) (kind : Kind) :
    closedUnderRule part p q kind ↔ rootOK kind (atRoot part p q) := by
  exact RestrictedLCA.root_rules_iff part p q kind

/-- `thm:tree` Stability and refinement of the finest partition. -/
theorem least_stable {X : Type} (R : Rows X) (S : Finset X) :
    Stable R S (finest R S) ∧
      ∀ part, Stable R S part → ∀ x ∈ S, block S (finest R S) x ⊆ block S part x := by
  exact RestrictedLCA.least_stable R S

/-- `thm:tree` Recursive realization agrees with finest-partition recursion. -/
theorem greedy_iff {X : Type} (R : Rows X) (S : Finset X) :
    Builds R true S ↔ Builds R false S := by
  exact RestrictedLCA.greedy_iff R S

/-- `thm:normal` A tree-child path witnesses comparability. -/
theorem private_tip {V : Type} [PartialOrder V] [Finite V] (tree : TreePaths V)
    (u : V) : ∃ x : V, IsMin x ∧ x ≤ u ∧ ∀ v, x ≤ v → v ≤ u ∨ u ≤ v := by
  exact RestrictedLCA.private_tip tree u

/-- `thm:normal` Private leaf in each cluster of a tree-child order. -/
theorem private_clusters {V : Type} [PartialOrder V] [Finite V] (tree : TreePaths V) :
    Private (Set.range (fun u : V => {x : V | IsMin x ∧ x ≤ u})) := by
  exact RestrictedLCA.private_clusters tree

/-- `thm:normal` A nonsingleton cluster has a Hasse child with sole parent. -/
theorem private_child {X : Type} [Finite X] (C : Set (Set X))
    (priv : Private C) (singles : ∀ x, ({x} : Set X) ∈ C)
    (A : Set X) (ha : A ∈ C) (ha' : ¬A.Subsingleton) :
    ∃ B ∈ C, B ⊂ A ∧ ∀ D ∈ C, B ⊂ D → A ⊆ D := by
  exact RestrictedLCA.private_child C priv singles A ha ha'

/-- `thm:normal` Quadratic bound on private cluster families. -/
theorem private_size {X : Type} [Finite X] (C : Set (Set X)) (priv : Private C) :
    C.ncard ≤ Nat.card X ^ 2 := by
  exact RestrictedLCA.private_size C priv

/-- `thm:normal` Join clusters in a finite tree-child order. -/
theorem tips_join {V : Type} [PartialOrder V] [Finite V] (tree : TreePaths V) (x y : V)
    (hx : IsMin x) (hy : IsMin y) (T : Set V) :
    ClusterJoin (Set.range tips) x y T ↔
      ∃ u, JoinAt Set.univ x y u ∧ T = tips u := by
  exact RestrictedLCA.tips_join tree x y hx hy T

/-- `thm:normal` Inclusion of LCA clusters detects ancestry. -/
theorem tips_order {V : Type} [PartialOrder V] (x y u v : V)
    (hx : IsMin x) (hy : IsMin y) (hu : JoinAt Set.univ x y u) :
    tips u ⊆ tips v ↔ u ≤ v := by
  exact RestrictedLCA.tips_order x y u v hx hy hu

/-- `thm:normal` Selected common ancestors preserve existence and ambiguity. -/
theorem support_sample {V : Type} [PartialOrder V] [Finite V] (X : Set V) (P : Set (V × V))
    (h : ∀ p ∈ P, ∃ u, p.1 ≤ u ∧ p.2 ≤ u) :
    ∃ S : Set V, X ⊆ S ∧ S.ncard ≤ X.ncard + 2 * P.ncard ∧
      ∀ p ∈ P, (∃ a ∈ S, p.1 ≤ a ∧ p.2 ≤ a) ∧
        ∀ u, JoinAt S p.1 p.2 u ↔ JoinAt Set.univ p.1 p.2 u := by
  exact RestrictedLCA.support_sample X P h

/-- `thm:normal` Principal downsets reflect the order of selected nodes. -/
theorem principal_order {V : Type} [PartialOrder V] (S : Set V) (u v : V) (hu : u ∈ S) :
    principal S u ⊆ principal S v ↔ u ≤ v := by
  exact RestrictedLCA.principal_order S u v hu

/-- `thm:normal` The principal downsets and singletons have private tips. -/
theorem tagged_private {V : Type} [PartialOrder V] (S : Set V) (hne : S.Nonempty) :
    Private (tagged S) ∧ S ∈ tagged S ∧ (∀ x ∈ S, ({x} : Set V) ∈ tagged S) ∧
      ∀ A ∈ tagged S, A ⊆ S := by
  exact RestrictedLCA.tagged_private S hne

/-- `thm:normal` Pair joins in the private family agree with the selected order. -/
theorem tagged_join {V : Type} [PartialOrder V] (S : Set V) (x y : V) (hx : x ∈ S) (hy : y ∈ S)
    (hub : ∃ a ∈ S, x ≤ a ∧ y ≤ a) (hmin : IsMin x) (T : Set V) :
    ClusterJoin (tagged S) x y T ↔
      ∃ u, JoinAt S x y u ∧ T = principal S u := by
  exact RestrictedLCA.tagged_join S x y hx hy hub hmin T

/-- `thm:normal` The private family uses at most two extra labels per pair and preserves all joins. -/
theorem normal_profile {V : Type} [PartialOrder V] [Finite V] (X : Set V) (P : Set (V × V))
    (hne : X.Nonempty) (hx : ∀ x ∈ X, IsMin x)
    (hp : ∀ p ∈ P, p.1 ∈ X ∧ p.2 ∈ X)
    (h : ∀ p ∈ P, ∃ u, p.1 ≤ u ∧ p.2 ≤ u) :
    ∃ S : Set V, X ⊆ S ∧ S.ncard ≤ X.ncard + 2 * P.ncard ∧ Private (tagged S) ∧
      ∀ p ∈ P, ∀ T, ClusterJoin (tagged S) p.1 p.2 T ↔
        ∃ u ∈ S, JoinAt Set.univ p.1 p.2 u ∧ T = principal S u := by
  exact RestrictedLCA.normal_profile X P hne hx hp h

/-- `thm:level` Adding overlap kernels preserves both overlap constraints. -/
theorem meet_completion {X : Type} (C : Set (Set X)) (h : LevelLaw C) :
    Meets (Intersections C) ∧ LevelLaw (Intersections C) ∧
      (GallLaw C → GallLaw (Intersections C)) := by
  exact RestrictedLCA.meet_completion C h

/-- `thm:level` Represented joins survive completion by intersections. -/
theorem intersection_join {X : Type} (C : Set (Set X)) (x y : X) (U : Set X)
    (h : ClusterJoin C x y U) : ClusterJoin (Intersections C) x y U := by
  exact RestrictedLCA.intersection_join C x y U h

/-- `thm:level` A prescribed cluster table extends exactly when the local tests pass. -/
theorem table_completion {X : Type} (C : Set (Set X)) (gall : Bool)
    (P : Set (X × X)) (T : X × X → Set X) (ht : ∀ p ∈ P, T p ∈ C) :
    (LevelLaw C ∧ (gall = true → GallLaw C) ∧
      ∀ p ∈ P, ClusterJoin C p.1 p.2 (T p)) ↔
    ∃ F, C ⊆ F ∧ Meets F ∧ LevelLaw F ∧ (gall = true → GallLaw F) ∧
      ∀ p ∈ P, ClusterJoin F p.1 p.2 (T p) := by
  exact RestrictedLCA.table_completion C gall P T ht

/-- `lem:encode` Equality of joins forces the Boolean gate. -/
theorem equality_colours {V : Type} [PartialOrder V] (C : Set V) (U A B : V)
    (fork : Fork C U A B) (x y z w v : V) (a b c d : Bool)
    (hx : Side A B x a) (hy : Side A B y b) (hz : Side A B z c) (hw : Side A B w d)
    (hxy : JoinAt C x y v) (hzw : JoinAt C z w v) : boolEquality a b c d := by
  exact RestrictedLCA.equality_colours C U A B fork x y z w v a b c d hx hy hz hw hxy hzw

/-- `lem:encode` The two-lane table realizes the gate. -/
theorem lane_table (a b c d : Bool) :
    (if a = b then some a else none) = (if c = d then some c else none) ↔
      boolEquality a b c d := by
  exact RestrictedLCA.lane_table a b c d

/-- `lem:encode` Both queries recover the selector bit. -/
theorem anchor_query {V : Type} [PartialOrder V] (C : Set V) (U A B : V)
    (fork : Fork C U A B) (x y z v w : V) (d : Bool)
    (hx : Side A B x d) (hy : Side A B y false) (hz : Side A B z true)
    (hxy : JoinAt C x y v) (hxz : JoinAt C x z w) :
    (U ≤ v ↔ d = true) ∧ (w < U ↔ d = true) := by
  exact RestrictedLCA.anchor_query C U A B fork x y z v w d hx hy hz hxy hxz

/-- `lem:binary` Disjoint nonempty binary child sets force opposite colors. -/
theorem anchor_sides (a b c : Finset Bool) (ha : a.Nonempty) (hb : b.Nonempty)
    (hc : c.Nonempty) (hac : Disjoint a c) (hbc : Disjoint b c) :
    ∃ t : Bool, a = {t} ∧ b = {t} ∧ c = {!t} := by
  exact RestrictedLCA.anchor_sides a b c ha hb hc hac hbc

/-- `lem:binary` Two proper covering vertices separate exclusive labels. -/
theorem cover_fork {V : Type} [PartialOrder V] (C : Set V) (U A B : V) (hu : U ∈ C)
    (h : TwoCover C U A B) : Fork C U A B := by
  exact RestrictedLCA.cover_fork C U A B hu h

/-- `lem:binary` Two copies crossing a common opposite label agree in color. -/
theorem cover_anchored {V : Type} [PartialOrder V] (C : Set V) (U A B : V)
    (h : TwoCover C U A B) (x y z : V) (hx : x < U) (hy : y < U) (hz : z < U)
    (hxc : x ∈ C) (hyc : y ∈ C) (hzc : z ∈ C)
    (hxz : JoinAt C x z U) (hyz : JoinAt C y z U) :
    ∃ b : Bool, Side A B x b ∧ Side A B y b ∧ Side A B z (!b) := by
  exact RestrictedLCA.cover_anchored C U A B h x y z hx hy hz hxc hyc hzc hxz hyz

/-- `lem:binary` Binary branching supplies a separating fork. -/
theorem binary_fork {V : Type} [PartialOrder V] (U A B : V) (h : BinaryAt U A B) :
    Fork Set.univ U A B := by
  exact RestrictedLCA.binary_fork U A B h

/-- `lem:binary` Exclusive child colors at a binary vertex. -/
theorem binary_anchored {V : Type} [PartialOrder V] (U A B : V) (h : BinaryAt U A B)
    (x y z : V) (hx : x < U) (hy : y < U) (hz : z < U)
    (hxz : JoinAt Set.univ x z U) (hyz : JoinAt Set.univ y z U) :
    ∃ b : Bool, Side A B x b ∧ Side A B y b ∧ Side A B z (!b) := by
  exact RestrictedLCA.binary_anchored U A B h x y z hx hy hz hxz hyz

/-- `lem:binary` A gate equality at a binary anchor enforces the Boolean relation. -/
theorem binary_gate {V : Type} [PartialOrder V] (U A B : V) (h : BinaryAt U A B)
    (x y z w v : V) (a b c d : Bool)
    (hx : Side A B x a) (hy : Side A B y b) (hz : Side A B z c) (hw : Side A B w d)
    (hxy : JoinAt Set.univ x y v) (hzw : JoinAt Set.univ z w v) : boolEquality a b c d := by
  exact RestrictedLCA.binary_gate U A B h x y z w v a b c d hx hy hz hw hxy hzw

/-- `lem:shield` Outside marker constraints isolate each coded leaf. -/
theorem outside_marker {X : Type} (C : Set (Set X)) (U W Q : Set X) (x o : X)
    (hu : U ∈ C) (hw : ClusterJoin C x o W) (huq : U ⊂ Q)
    (hy : ∀ y ∈ U, y ≠ x → ∃ D, ClusterJoin C y o D ∧ W ⊂ D)
    (a : X) (ha : a ∈ U) (haq : ClusterJoin C a o Q) :
    W ∈ C ∧ x ∈ W ∧ ¬W ⊆ U ∧ ∀ y ∈ U, y ∈ W → y = x := by
  exact RestrictedLCA.outside_marker C U W Q x o hu hw huq hy a ha haq

/-- `lem:shield` Private leaves and twins force a two-way cover at the anchor. -/
theorem normal_cover {X : Type} [Finite X] (C : Set (Set X)) (U : Set X) (a b : X)
    (ha : {a} ∈ C) (hb : {b} ∈ C) (ha' : {a} ⊂ U) (hb' : {b} ⊂ U)
    (priv : Private C)
    (twin : ∀ x ∈ U, ∃ y ∈ U, y ≠ x ∧ ∃ D ∈ C, D ⊂ U ∧ x ∈ D ∧ y ∈ D)
    (shield : ∀ x ∈ U, x ≠ a → x ≠ b → ∃ W ∈ C, x ∈ W ∧ ¬W ⊆ U ∧
      ∀ y ∈ U, y ∈ W → y = x) :
    ∃ A B, TwoCover C U A B := by
  exact RestrictedLCA.normal_cover C U a b ha hb ha' hb' priv twin shield

/-- `lem:shield` The normal witness has private leaves. -/
theorem normal_private {I : Type} (f : I → Bool) : Private (normalFamily f) := by
  exact RestrictedLCA.normal_private f

/-- `lem:shield` Pair joins in the normal witness follow the color table. -/
theorem normal_join {I : Type} (f : I → Bool) (i j : I) (hne : i ≠ j) :
    ClusterJoin (normalFamily f) (.copy i) (.copy j)
      (if f i = f j then wing f (f i) else inside) := by
  exact RestrictedLCA.normal_join f i j hne

/-- `lem:shield` Marker joins in the normal witness. -/
theorem normal_outside {I : Type} (f : I → Bool) (i : I) (x : Mark I) (hx : x ∈ inside) :
    ClusterJoin (normalFamily f) x (.out i)
      (if x = .copy i then marker i else Set.univ) := by
  exact RestrictedLCA.normal_outside f i x hx

/-- `lem:shield` The normal family realizes simultaneous gate joins. -/
theorem normal_gate {I : Type} (f : I → Bool) (a b c d : I)
    (hab : a ≠ b) (hcd : c ≠ d) (h : boolEquality (f a) (f b) (f c) (f d)) :
    ∃ D, ClusterJoin (normalFamily f) (.copy a) (.copy b) D ∧
      ClusterJoin (normalFamily f) (.copy c) (.copy d) D := by
  exact RestrictedLCA.normal_gate f a b c d hab hcd h

/-- `lem:gall` Exclusive sides of overlapping clusters force the upper join. -/
theorem overlap_fork {X : Type} (C : Set (Set X)) (h : LevelLaw C)
    (U A B : Set X) (ha : A ∈ C) (hb : B ∈ C) (ha' : A ⊂ U) (hb' : B ⊂ U)
    (ht : Touch A B) (a b : X) (haa : a ∈ A) (hbb : b ∈ B)
    (hu : ClusterJoin C a b U) : Fork C U A B := by
  exact RestrictedLCA.overlap_fork C h U A B ha hb ha' hb' ht a b haa hbb hu

/-- `lem:gall` Two maximal clusters cover all proper clusters through a common label. -/
theorem gall_cover {X : Type} [Finite X] (C : Set (Set X)) (h : LevelLaw C)
    (hg : GallLaw C) (U P Q : Set X) (a b t : X) (hu : ClusterJoin C a b U)
    (hp : ClusterJoin C a t P) (hq : ClusterJoin C b t Q) (hp' : P ⊂ U) (hq' : Q ⊂ U) :
    ∃ A B, Fork C U A B ∧ Side A B {a} false ∧ Side A B {b} true ∧
      ∀ D ∈ C, D ⊂ U → t ∈ D → D ⊆ A ∨ D ⊆ B := by
  exact RestrictedLCA.gall_cover C h hg U P Q a b t hu hp hq hp' hq'

/-- `lem:gall` Gall anchors force exclusive colors for copies and their marker. -/
theorem gall_anchored {X : Type} (C : Set (Set X)) (U A B : Set X) (t : X)
    (hf : Fork C U A B) (cover : ∀ D ∈ C, D ⊂ U → t ∈ D → D ⊆ A ∨ D ⊆ B)
    (x y z : X)
    (hpair : ∀ w ∈ ({x,y,z} : Set X), ∃ D, ClusterJoin C w t D ∧ D ⊂ U)
    (hxz : ClusterJoin C x z U) (hyz : ClusterJoin C y z U) :
    ∃ d : Bool, Side A B {x} d ∧ Side A B {y} d ∧ Side A B {z} (!d) := by
  exact RestrictedLCA.gall_anchored C U A B t hf cover x y z hpair hxz hyz

/-- `lem:third` A third overlapping cluster confines all copies to one side. -/
theorem third_side {X : Type} (C : Set (Set X)) (h : LevelLaw C)
    (U A B S : Set X) (fork : Fork C U A B) (hs : S ∈ C) (ht : Touch A B)
    (has : Touch A S)
    (x y : X) (P : Set X) (hx : x ∈ A) (hy : y ∈ B)
    (hp : ClusterJoin C x y P) (hpu : P ⊂ U)
    (Z : Set X) (hz : Z ⊆ P) (hne : ∀ z ∈ Z, z ∉ S) :
    ∃ d : Bool, ∀ z ∈ Z, Side A B ({z} : Set X) d := by
  exact RestrictedLCA.third_side C h U A B S fork hs ht has x y P hx hy hp hpu Z hz hne

/-- `lem:fan` The common core template satisfies the overlap law. -/
theorem fan_level {X J : Type} (code : X → Option J) : LevelLaw (fan code) := by
  exact RestrictedLCA.fan_level code

/-- `lem:fan` The two-sided template precludes triple overlaps. -/
theorem fan_gall {X : Type} (code : X → Option Bool) : GallLaw (fan code) := by
  exact RestrictedLCA.fan_gall code

/-- `lem:fan` A noncore record determines joins in the template. -/
theorem fan_join {X J : Type} (code : X → Option J) (x y : X) (hne : x ≠ y)
    (i : J) (hx : code x = some i) :
    ClusterJoin (fan code) x y (if code y = none ∨ code y = some i then
      petals code i else Set.univ) := by
  exact RestrictedLCA.fan_join code x y hne i hx

/-- `thm:hardness` Encoding a positive one-in-three clause. -/
theorem exact_one_gadget (a b c : Bool) :
    (∃ z, boolEquality a b z false ∧ boolEquality z c true false) ↔
      bit a + bit b + bit c = 1 := by
  exact RestrictedLCA.exact_one_gadget a b c

/-- `thm:closure` Encoding a clause with the selector. -/
theorem selector_gadget (a b c d : Bool) :
    (∃ z w, boolEquality a b z false ∧ boolEquality c d w false ∧ boolEquality z w true false) ↔
      bit a + bit b + bit c + bit d = 1 := by
  exact RestrictedLCA.selector_gadget a b c d

/-- `thm:closure` The feasible selector test characterizes unsatisfiability. -/
theorem selector_forced (C : List Clause) :
    (∃ value, SelectorModel C true value) ∧
    ((∀ d value, SelectorModel C d value → d = true) ↔
      ¬ ∃ value, ∀ c ∈ C, clauseSum value c = 1) := by
  exact RestrictedLCA.selector_forced C

/-- `thm:closure` Each selector comparison is universal exactly for an unsatisfiable input. -/
theorem selector_queries {V : Type} [PartialOrder V] (L : List Clause) (C : Set V) (U A B : V)
    (fork : Fork C U A B) (x : Bool → V) (y z : V) (v w : Bool → V)
    (hx : ∀ d, Side A B (x d) d) (hy : Side A B y false) (hz : Side A B z true)
    (hxy : ∀ d, JoinAt C (x d) y (v d)) (hxz : ∀ d, JoinAt C (x d) z (w d)) :
    ((∀ d value, SelectorModel L d value → U ≤ v d) ↔
      ¬ ∃ value, ∀ c ∈ L, clauseSum value c = 1) ∧
    ((∀ d value, SelectorModel L d value → w d < U) ↔
      ¬ ∃ value, ∀ c ∈ L, clauseSum value c = 1) := by
  exact RestrictedLCA.selector_queries L C U A B fork x y z v w hx hy hz hxy hxz

/-- `thm:strict` Forbidding strict descent forces the upper join. -/
theorem top_test {V : Type} [PartialOrder V] (C : Set V) (U p x y : V)
    (hu : U ∈ C) (hx : x ≤ U) (hy : y ≤ U) (hp : JoinAt C x y p) :
    (¬p < U) ↔ p = U := by
  exact RestrictedLCA.top_test C U p x y hu hx hy hp

/-- `thm:strict` Strict prohibitions force the Boolean gate. -/
theorem strict_gate {V : Type} [PartialOrder V] (C : Set V) (U A B : V)
    (fork : Fork C U A B) (x y z w p q r : V) (a b c d : Bool)
    (hx : Side A B x a) (hy : Side A B y b) (hz : Side A B z c) (hw : Side A B w d)
    (hxy : JoinAt C x y p) (hzw : JoinAt C z w q) (hxz : JoinAt C x z r)
    (hp : ¬p < q) (hq : ¬q < p) (hr : ¬p < r) : boolEquality a b c d := by
  exact RestrictedLCA.strict_gate C U A B fork x y z w p q r a b c d hx hy hz hw hxy hzw hxz hp hq hr

end RestrictedLCAChallenge
