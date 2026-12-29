module

public import OneComponentNormal.GraphIso
public import OneComponentNormal.Recurrence
public import OneComponentNormal.Extremal

@[expose] public noncomputable section

namespace OneComponentNormal.Network

open Core
variable {X : Finset ℕ} {k : ℕ} {G H : Network X k} {f g : G.V → Core}

theorem Read.mem (hf : G.Read f) (hn : G.Normal) (hc : (f G.root).Canonical) :
    f G.root ∈ networkObjects X k := by
  refine Finset.mem_biUnion.mpr ⟨G.D, Finset.mem_powersetCard.mpr ⟨G.subset, G.card⟩,
    (mem_objects_iff _ _ _ _).mpr ⟨hf.leaves, ?_, (normal_read_iff hf).mp hn, hc⟩⟩
  simp only [hf.marks, Finset.empty_val, zero_add]

/-- `lem:fold` A counted term is precisely a canonical reading of a normal network. -/
theorem folding_iff (X : Finset ℕ) (k : ℕ) (t : Core) :
    t ∈ networkObjects X k ↔
      t.Canonical ∧ ∃ (G : Network X k) (f : G.V → Core), G.Normal ∧ G.Read f ∧ f G.root = t := by
  constructor
  · intro h
    obtain ⟨D, hD, ht⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hs, hk⟩ := Finset.mem_powersetCard.mp hD
    obtain ⟨hl, hm, hn, hc⟩ := (mem_objects_iff _ _ _ _).mp ht
    let G : Network X k := {
      V := Core
      verts := t.nodes
      distinct := nodes_nodup (by rw [hl]; exact Finset.nodup _)
      root := t
      D := D
      subset := hs
      card := hk
      kids := children
      hyb := hybrids
      tips := taxa
      incoming := nodes_balance t
      retics := by simpa only [nodes_hybrids, Finset.empty_val, zero_add] using hm
      labels := by rw [nodes_taxa, hl]
      rank := size
      acyclic := fun _ _ _ hu => size_child hu
      degree := by
        intro u _
        cases u with
        | leaf x => exact Or.inl ⟨x, rfl, rfl, rfl⟩
        | mark x v => exact Or.inr (Or.inl ⟨x, v, rfl, rfl, rfl⟩)
        | fork a b => exact Or.inr (Or.inr ⟨a, b, rfl, rfl, rfl⟩) }
    have hr : G.Read id := fun _ _ => ⟨(Multiset.map_id _).symm, rfl, rfl⟩
    exact ⟨hc, G, id, (normal_read_iff hr).mpr hn, hr, rfl⟩
  · rintro ⟨hc, G, f, hn, hf, rfl⟩
    exact hf.mem hn hc

/-- `thm:graphs` Network isomorphism classes correspond bijectively to counted cores. -/
theorem graph_equiv (X : Finset ℕ) (k : ℕ) :
    Nonempty (Quot (fun G H : {N : Network X k // N.Normal} => G.val.Iso H.val) ≃
      ↥(networkObjects X k)) := by
  let S := {N : Network X k // N.Normal}
  let R : S → S → Prop := fun G H => G.val.Iso H.val
  choose code hcode hcanon using (fun G : S => canonical_read G.val)
  let enc (G : S) : ↥(networkObjects X k) :=
    ⟨code G G.val.root, (hcode G).mem G.property (hcanon G)⟩
  have rel (G H : S) : R G H ↔ enc G = enc H :=
    (iso_iff_root (hcode G) (hcode H) (hcanon G) (hcanon H)).trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let q : Quot R → ↥(networkObjects X k) := Quot.lift enc fun _ _ => (rel _ _).mp
  refine ⟨Equiv.ofBijective q ⟨?_, ?_⟩⟩
  · intro a b
    induction a using Quot.ind with
    | _ G =>
      induction b using Quot.ind with
      | _ H => exact fun h => Quot.sound ((rel G H).mpr h)
  · rintro ⟨t, ht⟩
    obtain ⟨hc, G, f, hn, hf, rfl⟩ := (folding_iff X k t).mp ht
    let N : S := ⟨G, hn⟩
    exact ⟨Quot.mk R N, Subtype.ext ((hcode N).unique hf (hcanon N) hc)⟩

/-- `thm:graphs` The graph quotient and the finite specification have the same cardinality. -/
theorem graph_count (X : Finset ℕ) (k : ℕ) : Network.graphCount X k = networkCount X k := by
  obtain ⟨e⟩ := graph_equiv X k
  rw [graphCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, networkCount]

/-- `cor:count` Complementation identifies the extremal count with the graph quotient. -/
theorem graph_extreme (X : Finset ℕ) (h : 2 ≤ X.card) :
    Network.graphCount X (X.card - 2) = X.card.choose 2 * (X.card - 2).factorial ^ 2 := by
  rw [graph_count, ← extremal_count_formula, networkCount, networkObjects, extremalCount]
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨D, ⟨hs, hk⟩, ht⟩
    refine ⟨X \ D, ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hs, hk]; omega
    · rwa [Finset.sdiff_sdiff_eq_self hs]
  · rintro ⟨U, ⟨hs, hk⟩, ht⟩
    refine ⟨X \ U, ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hs, hk]
    · rwa [Finset.sdiff_sdiff_eq_self hs]

end OneComponentNormal.Network
