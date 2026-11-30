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
        Σ p : Label↪Internal, Σ κ : Label→Fin 3, MarkedPairing (StubCore p) Label) := by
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
    finiteProbability (MarkHit (Label := by
  exact TwoCard.fixed_mark_hit_probability_le Q D

end

section

theorem joint_mark_probability_eq {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label] [Fintype (Pairing Core)]
    (D : ∀ Q : Pairing Core, Finset (EdgeRepresentative Q)) :
    finiteProbability (JointMarkHit (Label := by
  exact TwoCard.joint_mark_probability_eq D

end

section

theorem joint_mark_probability_le {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label] [Fintype (Pairing Core)]
    (D : ∀ Q : Pairing Core, Finset (EdgeRepresentative Q)) :
    finiteProbability (JointMarkHit (Label := by
  exact TwoCard.joint_mark_probability_le D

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

end RigidCoreTwoCardsChallenge
