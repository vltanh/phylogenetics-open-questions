import TwoCard.Main

namespace RigidCoreTwoCardsChallenge

open TwoCard
open scoped BigOperators

section

theorem restore_leaf {G : Graph} {x p : ℕ} (hs : Symmetric G)
    (h : Leaf G x p) : G = attach (erase G {x}) p x := by
  exact TwoCard.restore_leaf hs h

end

section

theorem binary_inverse {G C : Graph} {x : ℕ} (hs : Symmetric G)
    (d : LeafDeletion G x C) :
    G = insertEdge C d.left d.right d.parent x := by
  exact TwoCard.binary_inverse hs d

end

section

theorem simple_card_insertion {G C : Graph} {x : ℕ}
    (hg : Simple G) (hc : Simple C) (d : LeafDeletion G x C) :
    EdgeInsertion C d.left d.right d.parent x := by
  exact TwoCard.simple_card_insertion hg hc d

end

section

theorem rigid_two_card_size_free {Y : Finset ℕ} {C G A B : Graph}
    {a b c d p q x y : ℕ}
    (hc : Simple C) (hr : Rigid Y C) (hY : Y ⊆ C.vertices)
    (g : TwoInsertions C a b c d p q x y)
    (hG : Simple G) (hA : Simple A) (hB : Simple B)
    (dx : LeafCard G x A) (dy : LeafCard G y B)
    (fx : Iso (insert y Y) A (insertEdge C c d q y))
    (fy : Iso (insert x Y) B (insertEdge C a b p x)) :
    Equivalent (insert x (insert y Y)) G
      (insertEdge (insertEdge C c d q y) a b p x) := by
  exact TwoCard.rigid_two_card_size_free hc hr hY g hG hA hB dx dy fx fy

end

section

theorem decoration_simple {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (hc : Simple C) (g : DecorationGeometry C S a b p) :
    ∀ T : Finset ℕ, T⊆S → Simple (decorate C T a b p) := by
  exact TwoCard.decoration_simple hc g

end

section

theorem decoration_rigid {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (hc : Simple C) (hr : Rigid ∅ C) (g : DecorationGeometry C S a b p) :
    ∀ T : Finset ℕ, T⊆S → Rigid T (decorate C T a b p) := by
  exact TwoCard.decoration_rigid hc hr g

end

section

theorem decoration_raw_card_exists {C : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ} (hc : Simple C) (g : DecorationGeometry C S a b p)
    (x : ℕ) (hx : x ∈ S) :
    Nonempty (LeafDeletion (decorate C S a b p) x
      (decorate C (S.erase x) a b p)) := by
  exact TwoCard.decoration_raw_card_exists hc g x hx

end

section

theorem asymmetric_generator_two_cards {C G A B : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ} {x y : ℕ}
    (hc : Simple C) (hr : Rigid ∅ C) (g : DecorationGeometry C S a b p)
    (hx : x∈S) (hy : y∈S) (hxy : x≠y)
    (hG : Simple G) (hA : Simple A) (hB : Simple B)
    (dx : LeafCard G x A) (dy : LeafCard G y B)
    (fx : Iso (S.erase x) A (decorate C (S.erase x) a b p))
    (fy : Iso (S.erase y) B (decorate C (S.erase y) a b p)) :
    Equivalent S G (decorate C S a b p) := by
  exact TwoCard.asymmetric_generator_two_cards hc hr g hx hy hxy hG hA hB dx dy fx fy

end

section

theorem asymmetric_generator_no_single_card {C : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ}
    (hc : Simple C) (hr : Rigid ∅ C) (g : DecorationGeometry C S a b p)
    (he : S.card<(generatorEdges C).card) :
    ∀ x∈S, ∃ H : Graph, Simple H ∧
      H.vertices=(decorate C S a b p).vertices ∧
      Nonempty (LeafDeletion H x (decorate C (S.erase x) a b p)) ∧
      ¬ Equivalent S (decorate C S a b p) H := by
  exact TwoCard.asymmetric_generator_no_single_card hc hr g he

end

section

theorem regular_splice_bijection (Core Label : Type*) :
    Nonempty (RegularSplice Core Label ≃ MarkedPairing Core Label) := by
  exact TwoCard.regular_splice_bijection Core Label

end

section

theorem original_pairing_bijection (Internal Label : Type*) :
    Nonempty
      ({P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} ≃
        Σ p : Label↪Internal, Σ _κ : Label→Fin 3, MarkedPairing (StubCore p) Label) := by
  exact TwoCard.original_pairing_bijection Internal Label

end

section
variable {Core Label : Type*} [LinearOrder Core] [Fintype Core] [Fintype Label]

theorem marked_edge_count (Q : Pairing Core) :
    Nat.card (FixedMarks Q Label)=
      (Nat.card Core/2).descFactorial (Nat.card Label)*2^(Nat.card Label) := by
  exact TwoCard.marked_edge_count Q

end

section

theorem original_canonical_bijection (Internal Label : Type*)
    [Fintype Internal] [Fintype Label] :
    Nonempty
      ({P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} ≃
        ParentChoices Internal Label × MarkedPairing (CanonicalCore Internal Label) Label) := by
  exact TwoCard.original_canonical_bijection Internal Label

end

section

theorem original_event_count (Internal Label : Type*) [Fintype Internal] [Fintype Label] :
    Nat.card {P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} =
      (Nat.card Internal).descFactorial (Nat.card Label)*3^(Nat.card Label)*
        Nat.card (Pairing (CanonicalCore Internal Label))*
        ((3*(Nat.card Internal-Nat.card Label)/2).descFactorial (Nat.card Label)*
          2^(Nat.card Label)) := by
  exact TwoCard.original_event_count Internal Label

end

section

theorem primitive_configuration_graph {Internal : Type*} [Fintype Internal]
    [DecidableEq Internal] (S : Finset ℕ)
    (P : Pairing (OriginalStubs Internal S)) (hE : OriginalEvent P)
    (internalName : Internal ↪ ℕ) :
    ∃ (p : S ↪ Internal) (M : MarkedPairing (StubCore p) S),
      pairingGraph P (originalOwner internalName (fun i : S => i.1)) =
        decorate (pairingGraph M.pairing (fun c : StubCore p => internalName c.1.1)) S
          (markedName S M (fun c : StubCore p => internalName c.1.1) false)
          (markedName S M (fun c : StubCore p => internalName c.1.1) true)
          (parentName S p internalName) ∧
      (Simple (pairingGraph P (originalOwner internalName (fun i : S => i.1))) →
        ¬ Simple (pairingGraph M.pairing (fun c : StubCore p => internalName c.1.1)) →
        ∃ i, MarkedDefect M (fun c : StubCore p => internalName c.1.1) i) := by
  exact TwoCard.primitive_configuration_graph S P hE internalName

end

section

theorem fixed_mark_hit_probability_le {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label]
    (Q : Pairing Core) (D : Finset (EdgeRepresentative Q)) :
    finiteProbability (MarkHit (Label := Label) Q D) ≤
      (Nat.card Label : ℝ) * (D.card : ℝ) / (Nat.card Core / 2 : ℕ) := by
  exact TwoCard.fixed_mark_hit_probability_le (Label := Label) Q D

end

section

theorem joint_mark_probability_eq {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label] [Fintype (Pairing Core)]
    (D : ∀ Q : Pairing Core, Finset (EdgeRepresentative Q)) :
    finiteProbability (JointMarkHit (Label := Label) D) =
      (∑ Q : Pairing Core, finiteProbability (MarkHit (Label := Label) Q (D Q))) /
        (Nat.card (Pairing Core) : ℝ) := by
  exact TwoCard.joint_mark_probability_eq (Label := Label) D

end

section

theorem joint_mark_probability_le {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label] [Fintype (Pairing Core)]
    (D : ∀ Q : Pairing Core, Finset (EdgeRepresentative Q)) :
    finiteProbability (JointMarkHit (Label := Label) D) ≤
      (Nat.card Label : ℝ) / (Nat.card Core / 2 : ℕ) *
        ((∑ Q : Pairing Core, ((D Q).card : ℝ)) / (Nat.card (Pairing Core) : ℝ)) := by
  exact TwoCard.joint_mark_probability_le (Label := Label) D

end

section
variable (G X : Type*) [Group G] [MulAction G X]
  [Fintype G] [Fintype X] [Fintype (OrbitSpace G X)]

theorem stabilizer_weighted_sum (f : OrbitSpace G X → ℝ) :
    (∑ x : X, (stabilizerSize G x : ℝ)*f (classOf G x)) =
      (Fintype.card G : ℝ)*∑ q : OrbitSpace G X, f q := by
  exact TwoCard.stabilizer_weighted_sum G X f

end

section
variable (G X : Type*) [Group G] [MulAction G X]
  [Fintype G] [Fintype X] [Fintype (OrbitSpace G X)]
variable [Nonempty X]

open scoped Classical in
theorem orbit_bad_probability_identity (bad : OrbitSpace G X → Prop) :
    orbitBadProbability G X bad =
      (∑ x : X, if bad (classOf G x) then (stabilizerSize G x : ℝ) else 0) /
        (∑ x : X, (stabilizerSize G x : ℝ)) := by
  exact TwoCard.orbit_bad_probability_identity G X bad

end

section
variable (G X : Type*) [Group G] [MulAction G X]
  [Fintype G] [Fintype X] [Fintype (OrbitSpace G X)]
variable [Nonempty X]

theorem orbit_bad_probability_le (bad : OrbitSpace G X → Prop) :
    orbitBadProbability G X bad ≤ labelledBadProbability G X bad +
      meanStabilizerExcess G X := by
  exact TwoCard.orbit_bad_probability_le G X bad

end

section

theorem orbit_probability_tendsto_zero
    (G X : ℕ → Type*)
    [∀ n, Group (G n)] [∀ n, MulAction (G n) (X n)]
    [∀ n, Fintype (G n)] [∀ n, Fintype (X n)]
    [∀ n, Nonempty (X n)]
    [∀ n, Fintype (OrbitSpace (G n) (X n))]
    (bad : ∀ n, OrbitSpace (G n) (X n) → Prop)
    (hl : Filter.Tendsto
      (fun n => labelledBadProbability (G n) (X n) (bad n))
      Filter.atTop (nhds 0))
    (ha : Filter.Tendsto
      (fun n => meanStabilizerExcess (G n) (X n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n => orbitBadProbability (G n) (X n) (bad n))
      Filter.atTop (nhds 0) := by
  exact TwoCard.orbit_probability_tendsto_zero G X bad hl ha

end

section
open Filter
open scoped Classical

theorem internal_vertex {V S : Finset ℕ} (p : InternalPerm V S) (v : ℕ) (hv : v ∈ V) :
    Equiv.Perm.ofSubtype p v ∈ V := by
  exact TwoCard.internal_vertex p v hv

end

section
open Filter
open scoped Classical

theorem internal_iso {G H : Graph} {V S : Finset ℕ}
    (hg : G.vertices = V) (hh : H.vertices = V)
    (hs : Supported G) (ht : Supported H) :
    Equivalent S G H ↔ ∃ p : InternalPerm V S, relabel p G = H := by
  exact TwoCard.internal_iso hg hh hs ht

end

section
open Filter
open scoped Classical

theorem network_action (V S : Finset ℕ) (F : Finset Graph)
    (hmem : ∀ G ∈ F, G.vertices = V ∧ Supported G)
    (hc : ∀ p : InternalPerm V S, ∀ G ∈ F, relabel p G ∈ F) :
    ∃ _act : MulAction (InternalPerm V S) ↥F,
      (∀ p : InternalPerm V S, ∀ G : ↥F, (p • G : ↥F).val = relabel p G) ∧
      (∀ G H : ↥F, classOf (InternalPerm V S) G = classOf (InternalPerm V S) H ↔
        Equivalent S G H) ∧
      (∀ G : ↥F, ∀ p : InternalPerm V S,
        p ∈ MulAction.stabilizer (InternalPerm V S) G ↔ relabel p G = G.val) := by
  exact TwoCard.network_action V S F hmem hc

end

section
open Filter
open scoped Classical

theorem built_rigid {S : Finset ℕ} {D : Graph} (h : Built S D) :
    Simple D ∧ Rigid S D ∧ S ⊆ D.vertices := by
  exact TwoCard.built_rigid h

end

section
open Filter
open scoped Classical

theorem separated_reconstructs {S : Finset ℕ} {D : Graph} (h : SeparatedHistory S D) :
    HasPair S D := by
  exact TwoCard.separated_reconstructs h

end

section
open Filter
open scoped Classical

theorem distinct_reconstructs {S : Finset ℕ} {D : Graph} (h : DistinctMarks S D) :
    EveryPair S D := by
  exact TwoCard.distinct_reconstructs h

end

section
open Filter
open scoped Classical

theorem frequency_mono (F : Finset Graph) {P Q : Graph → Prop}
    (h : ∀ G ∈ F, P G → Q G) : freq F P ≤ freq F Q := by
  exact TwoCard.frequency_mono F h

end

section
open Filter
open scoped Classical

theorem frequency_bound (F : Finset Graph) (P : Graph → Prop) :
    0 ≤ freq F P ∧ freq F P ≤ 1 := by
  exact TwoCard.frequency_bound F P

end

section
open Filter
open scoped Classical

theorem distinguish_marks {C D : Graph} {S : Finset ℕ} {a b p c d q : ℕ → ℕ}
    (hc : Simple C) (hd : Simple D) (g : DecorationGeometry C S a b p)
    (g' : DecorationGeometry D S c d q) (T : Finset ℕ) (ht : T ⊆ S)
    (f : Iso T (decorate C T a b p) (decorate D T c d q)) :
    ∃ σ : Iso ∅ C D, (∀ i, σ.toFun i = f.toFun i) ∧
      ∀ x ∈ T, ({a x, b x} : Finset ℕ).image σ.toFun = {c x, d x} := by
  exact TwoCard.distinguish_marks hc hd g g' T ht f

end

section
open Filter
open scoped Classical

theorem placement_count {S : Finset ℕ} {B F : Finset Graph} {M : ℕ}
    (s : Stock S B F M) (hl : S.card < M) :
    B.card * M.descFactorial S.card ≤
      (F.filter (EveryPair S)).card := by
  exact TwoCard.placement_count s hl

end

section
open Filter
open scoped Classical

theorem correction_limit (l : ℕ) :
    Tendsto (correction l) atTop (nhds 1) := by
  exact TwoCard.correction_limit l

end

section
open Filter
open scoped Classical

theorem fixed_leaf_limit (S : Finset ℕ) (B F : ℕ → Finset Graph)
    (W a b : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ha : Tendsto a atTop (nhds c)) (hb : Tendsto b atTop (nhds c))
    (hs : ∀ᶠ n in atTop, Stock S (B n) (F n) (3*n))
    (hl : ∀ᶠ n in atTop, a n * correction S.card n * W n ≤
      ((B n).card : ℝ) * (3*n).descFactorial S.card)
    (hu : ∀ᶠ n in atTop, ((F n).card : ℝ) ≤ b n * W n)
    (hn : ∀ᶠ n in atTop, (F n).Nonempty) :
    Tendsto (fun n => freq (F n) (EveryPair S)) atTop (nhds 1) := by
  exact TwoCard.fixed_leaf_limit S B F W a b c hc ha hb hs hl hu hn

end

section
open Filter
open scoped Classical

theorem parallel_penalty (M l : ℝ) (hM : 0 < M) (hl : 3 ≤ l) :
    2*l / (M+l-1+l*(l-1)/2) ≤ 2 / Real.sqrt M := by
  exact TwoCard.parallel_penalty M l hM hl

end

section
open Filter
open scoped Classical

theorem joint_bound (M l N B A T R H : ℝ)
    (hM : 0 < M) (hl : 3 ≤ l) (hn : 0 < N) (ha : 0 < A) (ht : 0 < T)
    (hr : 0 ≤ R) (hh : 0 ≤ H)
    (hu : B ≤ R*T + H*T*(2*l/(M+l-1)))
    (hd : A*T*(1+l*(l-1)/(2*(M+l-1))) ≤ N) :
    B / N ≤ R / A + H / A * (2 / Real.sqrt M) := by
  exact TwoCard.joint_bound M l N B A T R H hM hl hn ha ht hr hh hu hd

end

section
open Filter
open scoped Classical

theorem joint_limit (M l N B A T R H : ℕ → ℝ) (K : ℝ)
    (hm : Tendsto M atTop atTop) (hr : Tendsto (fun i => R i / A i) atTop (nhds 0))
    (hh : ∀ᶠ i in atTop, H i / A i ≤ K)
    (hp : ∀ᶠ i in atTop, 3 ≤ l i ∧ 0 < N i ∧ 0 < A i ∧ 0 < T i ∧
      0 ≤ R i ∧ 0 ≤ H i ∧ 0 ≤ B i)
    (hu : ∀ᶠ i in atTop, B i ≤ R i*T i + H i*T i*(2*l i/(M i+l i-1)))
    (hd : ∀ᶠ i in atTop, A i*T i*(1+l i*(l i-1)/(2*(M i+l i-1))) ≤ N i) :
    Tendsto (fun i => B i / N i) atTop (nhds 0) := by
  exact TwoCard.joint_limit M l N B A T R H K hm hr hh hp hu hd

end

section
open Filter
open scoped Classical

theorem side_count (l M : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ M) :
    (M+l-1).descFactorial l = (M+l-1)*(M+l-2).descFactorial (l-1) := by
  exact TwoCard.side_count l M hl hm

end

section
open Filter
open scoped Classical

theorem joint_reconstruction (S : ℕ → Finset ℕ) (F : ℕ → Finset Graph)
    (D : ℕ → Graph → Prop) (M A R H T : ℕ → ℝ) (K : ℝ)
    (hm : Tendsto M atTop atTop)
    (hr : Tendsto (fun i => R i / A i) atTop (nhds 0))
    (hh : ∀ᶠ i in atTop, H i / A i ≤ K)
    (hp : ∀ᶠ i in atTop, 3 ≤ ((S i).card : ℝ) ∧ (F i).Nonempty ∧
      0 < A i ∧ 0 < T i ∧ 0 ≤ R i ∧ 0 ≤ H i)
    (hu : ∀ᶠ i in atTop,
      (((F i).filter (fun G => ¬(D i G ∨ SeparatedHistory (S i) G))).card : ℝ)
        ≤ R i*T i + H i*T i*(2*(S i).card/(M i+(S i).card-1)))
    (hd : ∀ᶠ i in atTop, A i*T i*
      (1+((S i).card : ℝ)*((S i).card-1)/(2*(M i+(S i).card-1))) ≤ (F i).card) :
    Tendsto (fun i => freq (F i) (fun G => D i G ∨ HasPair (S i) G)) atTop (nhds 1) := by
  exact TwoCard.joint_reconstruction S F D M A R H T K hm hr hh hp hu hd

end

end RigidCoreTwoCardsChallenge
