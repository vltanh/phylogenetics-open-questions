module

public import BlobIsomorphism.Valence

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

variable {V : Type} [Finite V] {G : Network V} {a : V} {i : Set Key}

lemma mono_cut (hg : Binary G a) {S : Set V} {x y : V} (hs : Side G S x y)
    (hm : multiplicity G x y = 1) : place G a x ≠ place G a y := by
  obtain ⟨hf, hb⟩ := hg.cut S x y hs hm
  by_cases h : a ∈ S
  · have hx : a ∉ Sᶜ := fun h' => h' h
    have h' : Bridge G a Sᶜ y x := ⟨swap_side hs, hx, hb, hf⟩
    exact (different_place hg.toProper h' h'.inside h'.outside).symm
  · have h' : Bridge G a S x y := ⟨hs, h, hf, hb⟩
    exact different_place hg.toProper h' hs.inside hs.outside

/-- A nontrivial blob cannot have an internal vertex of degree at most one. -/
theorem blob_min_degree {V : Type} [Finite V] {G : Network V} {a : V} {i : Set Key}
    (hg : Binary G a) [Nontrivial (Part G a i)] (x : Part G a i) :
    2 ≤ degree (blob G a i) x := by
  by_contra! h
  let X : Set (Part G a i) := {x}
  obtain ⟨w, hw⟩ := exists_ne x
  obtain ⟨u, hu, v, hv, he⟩ := blob_connected hg.toProper i X ⟨x, rfl⟩ ⟨w, hw⟩
  have hu' : u = x := hu
  subst u
  let T := blob G a i
  have sym : UndirectedSymm T := fun p q => hg.symm p.val q.val
  let d : Incidence T x := ⟨(v, 0), mult_pos sym he⟩
  let : Fintype (Incidence T x) := Fintype.ofFinite _
  have hsub : Subsingleton (Incidence T x) := by
    rw [← Fintype.card_le_one_iff_subsingleton, ← Nat.card_eq_fintype_card]
    exact Nat.le_of_lt_succ h
  have hm : multiplicity G x.val v.val = 1 := by
    rw [← blob_mult]
    have hm := mult_pos sym he
    by_contra hn
    change multiplicity T x v ≠ 1 at hn
    let e : Incidence T x := ⟨(v, 1), by change 1 < multiplicity T x v; omega⟩
    have : (0 : ℕ) = 1 := congrArg (fun t : Incidence T x => t.val.2) (Subsingleton.elim d e)
    contradiction
  have hs : Side G (enlarge G a X) x.val v.val := by
    refine ⟨(enlarged_mem hg.toProper X x).mpr rfl,
      fun hv' => hv ((enlarged_mem hg.toProper X v).mp hv'), ?_⟩
    intro r hr s hs hrs
    obtain ⟨p, hp, q, _, rfl, rfl⟩ := enlarged_cross hr hs hrs
    have hp' : p = x := hp
    subst p
    let e : Incidence T x := ⟨(q, 0), mult_pos sym hrs⟩
    exact ⟨rfl, congrArg (fun t : Incidence T x => t.val.1.val) (Subsingleton.elim e d)⟩
  exact mono_cut hg hs hm (x.property.trans v.property.symm)

private lemma degree_partition {C : Type} (T : Table V C) (p : C → Prop)
    (hm : ∀ x, p (T.label x) → degree T x = 2)
    (hf : ∀ x, ¬ p (T.label x) → degree T x = 3) :
    Nat.card (Σ x, Incidence T x) = 2 * Nat.card V + Nat.card (Free T p) := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let X := {x : V // p (T.label x)}
  let f : X ⊕ Free T p ≃ V := Equiv.sumCompl (fun x => p (T.label x))
  let : Fintype X := Fintype.ofFinite _
  let : Fintype (Free T p) := Fintype.ofFinite _
  have hm' : ∀ x : X, Nat.card (Incidence T (f (.inl x))) = 2 := fun x => hm x.val x.property
  have hf' : ∀ x : Free T p, Nat.card (Incidence T (f (.inr x))) = 3 :=
    fun x => hf x.val x.property
  rw [Nat.card_sigma, ← Equiv.sum_comp f, Fintype.sum_sum_type]
  simp only [hm', hf', Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have he := Nat.card_congr f
  rw [Nat.card_sum] at he
  change Nat.card X * 2 + Nat.card (Free T p) * 3 = _
  omega

/-- The retained vertices of a binary blob have the claimed size without a shape hypothesis. -/
theorem blob_core_size {V : Type} [Finite V] {G : Network V} {a : V}
    {i : Set Key} {r : ℕ} (hg : Binary G a) [Nontrivial (Part G a i)]
    (hr : HasRank (blob G a i) r) :
    0 < r ∧ Nat.card (Free (blob G a i) marked) = 2 * r - 2 := by
  have h := degree_partition (blob G a i) marked
    (fun x hx => le_antisymm (marked_degree hg x hx) (blob_min_degree hg x))
    (fun x => free_degree hg x)
  unfold HasRank at hr
  omega

/-- Simple-graph size and degree bounds in terms of the cycle rank. -/
theorem blob_simple_bound {V : Type} [Finite V] {G : Network V} {a : V}
    {i : Set Key} {r : ℕ} (hg : Binary G a) [Nontrivial (Part G a i)]
    (hr : HasRank (blob G a i) r) :
    Nat.card (Node (core (blob G a i) marked)) ≤ 8 * (r - 1) ∧
      ∀ u, Nat.card {v // touch (core (blob G a i) marked) u v} ≤ 3 := by
  have ht := core_trivalent (blob_trivalent hg i) marked
  have hs := encoded_size ht
  rw [(blob_core_size hg hr).2] at hs
  exact ⟨by omega, encoded_degree ht⟩

/-- A rank-one blob has no free vertices. Each additional rank buys at most one bit. -/
theorem blob_symmetry {V : Type} [Finite V] {G : Network V} {a : V}
    {i : Set Key} {r : ℕ} (hg : Binary G a) [Nontrivial (Part G a i)]
    (hr : HasRank (blob G a i) r) :
    ∃ d : ℕ, d ≤ r - 1 ∧ Nat.card (Iso (blob G a i) (blob G a i)) = 2 ^ d := by
  obtain ⟨x, _, _⟩ := exists_pair_ne (Part G a i)
  obtain ⟨d, hd, he⟩ := symmetry_power (blob_trivalent hg i) (blob_connected hg.toProper i)
    (blob_seed hg x) (marked_locked hg.toProper i)
  rw [(blob_core_size hg hr).2] at hd
  exact ⟨d, by omega, he⟩

end BlobIsomorphismProof
