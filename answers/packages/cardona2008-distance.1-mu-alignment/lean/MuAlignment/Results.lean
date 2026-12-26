module

public import MuAlignment.Model

@[expose] public section

open scoped Classical

namespace MuAlignment

variable {n gap : ℕ} {G H K : Network n}

theorem rawCost_triangle (a b c : Fin n → ℕ) :
    rawCost a c ≤ rawCost a b + rawCost b c := by
  unfold rawCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  omega

theorem cappedCost_triangle (gap : ℕ) (a b c : Fin n → ℕ) :
    cappedCost gap a c ≤ cappedCost gap a b + cappedCost gap b c := by
  have h := rawCost_triangle a b c
  unfold cappedCost
  omega

theorem paddedCost_triangle (gap : ℕ) (a b c : Option (Fin n → ℕ)) :
    paddedCost gap a c ≤ paddedCost gap a b + paddedCost gap b c := by
  cases a <;> cases b <;> cases c <;> simp only [paddedCost] <;>
    first | exact cappedCost_triangle _ _ _ _ | omega | unfold cappedCost; omega

private theorem matching_card_le (m : Matching G H) :
    m.val.card ≤ @Fintype.card G.Vertex G.finite ∧
      m.val.card ≤ @Fintype.card H.Vertex H.finite := by
  split_ands
  · rw [← @Finset.card_univ G.Vertex G.finite]
    exact Finset.card_le_card_of_injOn Prod.fst (fun _ _ => @Finset.mem_univ G.Vertex G.finite _)
      (fun a ha b hb hab => Prod.ext hab (m.property.2.2.1 _ _ _ ha (hab.symm ▸ hb)))
  · rw [← @Finset.card_univ H.Vertex H.finite]
    exact Finset.card_le_card_of_injOn Prod.snd (fun _ _ => @Finset.mem_univ H.Vertex H.finite _)
      (fun a ha b hb hab => Prod.ext (m.property.2.2.2 _ _ _ ha (hab.symm ▸ hb)) hab)

theorem distance_attained (G H : Network n) (gap : ℕ) (h : Nonempty (Matching G H)) :
    ∃ matching : Matching G H, weight gap G H matching = distance gap G H := by
  obtain ⟨m⟩ := h
  have hnonempty : {d : ℕ | ∃ matching : Matching G H, weight gap G H matching = d}.Nonempty :=
    ⟨_, m, rfl⟩
  exact csInf_mem hnonempty

private def reverseMatching (m : Matching G H) : Matching H G := by
  classical
  let s := m.val.map (Equiv.prodComm _ _).toEmbedding
  have mem (u : G.Vertex) (v : H.Vertex) : (v, u) ∈ s ↔ (u, v) ∈ m.val := by
    simp [s, Equiv.prodComm, Prod.swap]
  exact ⟨s, (mem _ _).2 m.property.1, fun i => (mem _ _).2 (m.property.2.1 i),
    fun v u w a b => m.property.2.2.2 _ _ _ ((mem _ _).1 a) ((mem _ _).1 b),
    fun u v w a b => m.property.2.2.1 _ _ _ ((mem _ _).1 a) ((mem _ _).1 b)⟩

private theorem weight_reverse (m : Matching G H) :
    weight gap H G (reverseMatching m) = weight gap G H m := by
  simp only [weight, reverseMatching, Finset.sum_map, Finset.card_map, Function.Embedding.coeFn_mk,
    Equiv.prodComm_apply, Prod.swap]
  congr 1
  · congr 1
    funext p
    simp only [cappedCost, rawCost, add_comm]
  · rw [add_comm]

theorem distance_symm (G H : Network n) (gap : ℕ) :
    distance gap G H = distance gap H G := by
  unfold distance
  apply congrArg sInf
  apply Set.ext
  intro w
  exact ⟨fun ⟨m, hm⟩ => ⟨reverseMatching m, (weight_reverse m).trans hm⟩,
    fun ⟨m, hm⟩ => ⟨reverseMatching m, (weight_reverse m).trans hm⟩⟩

private noncomputable def eraseUnanchored (m : Matching G H) (u : G.Vertex) (v : H.Vertex)
    (hroot : u ≠ G.root) (hleaf : ∀ i, u ≠ G.leaf i) : Matching G H :=
  ⟨m.val.erase (u, v), ⟨Finset.mem_erase.mpr ⟨fun e => hroot (congrArg Prod.fst e.symm),
    m.property.1⟩, fun i => Finset.mem_erase.mpr ⟨fun e => hleaf i (congrArg Prod.fst e.symm),
    m.property.2.1 i⟩,
    fun _ _ _ ha hb => m.property.2.2.1 _ _ _ (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb),
    fun _ _ _ ha hb => m.property.2.2.2 _ _ _ (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)⟩⟩

private theorem weight_erase_saturated (m : Matching G H) (u : G.Vertex) (v : H.Vertex)
    (hroot : u ≠ G.root) (hleaf : ∀ i, u ≠ G.leaf i) (hmem : (u, v) ∈ m.val)
    (hcost : cappedCost gap (G.mu u) (H.mu v) = 2 * gap) :
    weight gap G H (eraseUnanchored m u v hroot hleaf) = weight gap G H m := by
  obtain ⟨ha, hb⟩ := matching_card_le m
  have hpos : 0 < m.val.card := Finset.card_pos.mpr ⟨_,hmem⟩
  have hcard := Finset.card_erase_of_mem hmem
  have hsum := Finset.sum_erase_add m.val (fun p => cappedCost gap (G.mu p.1) (H.mu p.2)) hmem
  dsimp only at hsum
  have hcount :
      (@Fintype.card G.Vertex G.finite - (m.val.erase (u,v)).card) +
        (@Fintype.card H.Vertex H.finite - (m.val.erase (u,v)).card) =
      ((@Fintype.card G.Vertex G.finite - m.val.card) +
        (@Fintype.card H.Vertex H.finite - m.val.card)) + 2 := by omega
  simp only [weight, eraseUnanchored, hcount, Nat.mul_add, Nat.mul_comm gap 2]
  omega

theorem optimal_without_saturated_pairs (G H : Network n) (gap : ℕ)
    (h : Nonempty (Matching G H)) :
    ∃ matching : Matching G H, weight gap G H matching = distance gap G H ∧
      ∀ u v, (u, v) ∈ matching.val → u ≠ G.root → (∀ i, u ≠ G.leaf i) →
        cappedCost gap (G.mu u) (H.mu v) < 2 * gap := by
  let sizes := {s : ℕ | ∃ m : Matching G H, weight gap G H m = distance gap G H ∧ m.val.card = s}
  have hn : sizes.Nonempty := by
    obtain ⟨m, hm⟩ := distance_attained G H gap h
    exact ⟨_, m, hm, rfl⟩
  obtain ⟨m, hm, hmin⟩ := csInf_mem hn
  refine ⟨m, hm, ?_⟩
  intro u v hmem hroot hleaf
  by_contra! h
  have hc : cappedCost gap (G.mu u) (H.mu v) = 2 * gap :=
    le_antisymm (min_le_left _ _) h
  let m' := eraseUnanchored m u v hroot hleaf
  have hm' : m'.val.card ∈ sizes :=
    ⟨m', (weight_erase_saturated m u v hroot hleaf hmem hc).trans hm, rfl⟩
  have hge := csInf_le (OrderBot.bddBelow _) hm'
  rw [← hmin] at hge
  exact (Finset.card_erase_lt_of_mem hmem).not_ge hge

private noncomputable def leftMate (m : Matching G H) (v : H.Vertex) : Option G.Vertex :=
  if h : ∃ u, (u, v) ∈ m.val then some (Classical.choose h) else none

private theorem leftMate_eq_some (m : Matching G H) (u : G.Vertex) (v : H.Vertex) :
    leftMate m v = some u ↔ (u, v) ∈ m.val := by
  unfold leftMate
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun eq => eq ▸ Classical.choose_spec h, fun hu =>
      m.property.2.2.2 _ _ _ (Classical.choose_spec h) hu⟩
  · rename_i h
    constructor
    · intro hc
      cases hc
    · intro hu
      exact (h ⟨u, hu⟩).elim

theorem matching_has_lossless_overlay (G H : Network n) (matching : Matching G H) :
    ∃ (Position : Type) (left : G.Vertex ↪ Position) (right : H.Vertex ↪ Position)
      (vertexFlags : Position → Bool × Bool) (flags : Position → Position → Bool × Bool),
      (∀ u v, left u = right v ↔ (u, v) ∈ matching.val) ∧
      (∀ i, left (G.leaf i) = right (H.leaf i)) ∧
      (∀ p, (vertexFlags p).1 = true ↔ ∃ u, left u = p) ∧
      (∀ p, (vertexFlags p).2 = true ↔ ∃ v, right v = p) ∧
      (∀ u v, (flags (left u) (left v)).1 = G.arc u v) ∧
      (∀ u v, (flags (right u) (right v)).2 = H.arc u v) := by
  classical
  let rightPosition (v : H.Vertex) : G.Vertex ⊕ H.Vertex :=
    (leftMate matching v).elim (Sum.inr v) Sum.inl
  have hr (u : G.Vertex) (v : H.Vertex) :
      Sum.inl u = rightPosition v ↔ (u, v) ∈ matching.val := by
    cases h : leftMate matching v with
    | none => simp [rightPosition, h, ← leftMate_eq_some]
    | some x => simp [rightPosition, h, ← leftMate_eq_some, eq_comm]
  let left : G.Vertex ↪ (G.Vertex ⊕ H.Vertex) := ⟨Sum.inl, Sum.inl_injective⟩
  let right : H.Vertex ↪ (G.Vertex ⊕ H.Vertex) := ⟨rightPosition, by
    intro v w h
    cases hv : leftMate matching v with
    | none =>
      cases hw : leftMate matching w with
      | none => simpa [rightPosition, hv, hw] using h
      | some w' => simp [rightPosition, hv, hw] at h
    | some u =>
      have hleft : Sum.inl u = rightPosition v := by simp [rightPosition, hv]
      exact matching.property.2.2.1 _ _ _ ((hr u v).1 hleft) ((hr u w).1 (hleft.trans h))⟩
  refine ⟨_, left, right,
    fun p => (decide (∃ u, left u = p), decide (∃ v, right v = p)),
    fun p q => (decide (∃ u v, left u = p ∧ left v = q ∧ G.arc u v = true),
      decide (∃ u v, right u = p ∧ right v = q ∧ H.arc u v = true)),
    hr, fun i => (hr _ _).2 (matching.property.2.1 i), fun _ => by simp, fun _ => by simp, ?_, ?_⟩
  · intro u v
    simp only [Function.Embedding.apply_eq_iff_eq]
    simp
  · intro u v
    simp only [Function.Embedding.apply_eq_iff_eq]
    simp

theorem cappedCost_eq_zero_iff (gap : ℕ) (hg : 0 < gap) (u v : Fin n → ℕ) :
    cappedCost gap u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hsum : rawCost u v = 0 := by unfold cappedCost at h; omega
    funext i
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin n => (u j - v j) + (v j - u j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold rawCost at hsum
    omega
  · rintro rfl
    simp [cappedCost, rawCost]

theorem zero_weight_same_mu (G H : Network n) (gap : ℕ) (hg : 0 < gap)
    (matching : Matching G H) (hw : weight gap G H matching = 0) :
    G.muMultiplicity = H.muMultiplicity := by
  unfold weight at hw
  have hsum : matching.val.sum (fun uv => cappedCost gap (G.mu uv.1) (H.mu uv.2)) = 0 := by
    omega
  have hne : gap ≠ 0 := hg.ne'
  have hgap : (@Fintype.card G.Vertex G.finite - matching.val.card) +
      (@Fintype.card H.Vertex H.finite - matching.val.card) = 0 := by
    apply (Nat.mul_eq_zero.mp ?_).resolve_left hne
    omega
  obtain ⟨hmG, hmH⟩ := matching_card_le matching
  have ha : matching.val.card = @Fintype.card G.Vertex G.finite := by omega
  have hb : matching.val.card = @Fintype.card H.Vertex H.finite := by omega
  have first_inj : (matching.val : Set (G.Vertex × H.Vertex)).InjOn Prod.fst := by
    intro a aM b bM heq
    exact Prod.ext heq (matching.property.2.2.1 _ _ _ aM (heq.symm ▸ bM))
  have second_inj : (matching.val : Set (G.Vertex × H.Vertex)).InjOn Prod.snd := by
    intro a aM b bM heq
    exact Prod.ext (matching.property.2.2.2 _ _ _ aM (heq.symm ▸ bM)) heq
  have fCover : matching.val.image Prod.fst = @Finset.univ G.Vertex G.finite := by
    apply Finset.eq_of_subset_of_card_le (fun _ _ => @Finset.mem_univ G.Vertex G.finite _)
    rw [Finset.card_image_of_injOn first_inj, @Finset.card_univ G.Vertex G.finite, ha]
  have sCover : matching.val.image Prod.snd = @Finset.univ H.Vertex H.finite := by
    apply Finset.eq_of_subset_of_card_le (fun _ _ => @Finset.mem_univ H.Vertex H.finite _)
    rw [Finset.card_image_of_injOn second_inj, @Finset.card_univ H.Vertex H.finite, hb]
  have someLeft (u : G.Vertex) : ∃ v : H.Vertex, (u, v) ∈ matching.val := by
    have h : u ∈ matching.val.image Prod.fst := fCover.symm ▸ @Finset.mem_univ G.Vertex G.finite u
    obtain ⟨⟨w, v⟩, hp, heq⟩ := Finset.mem_image.mp h
    change w = u at heq
    exact ⟨v, heq ▸ hp⟩
  let f (u : G.Vertex) : H.Vertex := Classical.choose (someLeft u)
  have hf (u : G.Vertex) : (u, f u) ∈ matching.val := Classical.choose_spec (someLeft u)
  have hinj : Function.Injective f := by
    intro u v heq
    exact matching.property.2.2.2 _ _ _ (hf u) (heq.symm ▸ hf v)
  have hsurj : Function.Surjective f := by
    intro v
    have h : v ∈ matching.val.image Prod.snd := sCover.symm ▸ @Finset.mem_univ H.Vertex H.finite v
    obtain ⟨⟨u, w⟩, hp, heq⟩ := Finset.mem_image.mp h
    change w = v at heq
    exact ⟨u, matching.property.2.2.1 _ _ _ (hf u) (heq ▸ hp)⟩
  let eqv := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hmu (u : G.Vertex) : H.mu (eqv u) = G.mu u := by
    symm
    apply (cappedCost_eq_zero_iff gap hg _ _).mp
    have hu := Finset.single_le_sum
      (f := fun uv : G.Vertex × H.Vertex => cappedCost gap (G.mu uv.1) (H.mu uv.2))
      (fun _ _ => Nat.zero_le _) (hf u)
    change cappedCost gap (G.mu u) (H.mu (f u)) ≤ _ at hu
    rw [hsum] at hu
    exact Nat.eq_zero_of_le_zero hu
  funext vector
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn eqv _ eqv.injective.injOn
    intro u hu
    exact Finset.mem_filter.mpr ⟨@Finset.mem_univ H.Vertex H.finite _, (hmu u).trans (Finset.mem_filter.mp hu).2⟩
  · apply Finset.card_le_card_of_injOn eqv.symm _ eqv.symm.injective.injOn
    intro v hv
    refine Finset.mem_filter.mpr ⟨@Finset.mem_univ G.Vertex G.finite _, ?_⟩
    have he := hmu (eqv.symm v)
    rw [eqv.apply_symm_apply] at he
    exact he.symm.trans (Finset.mem_filter.mp hv).2

theorem zero_distance_implies_iso (G H : Network n) (gap : ℕ) (hg : 0 < gap)
    (available : Nonempty (Matching G H))
    (source_separation : G.muMultiplicity = H.muMultiplicity → Isomorphic G H)
    (hzero : distance gap G H = 0) : Isomorphic G H := by
  obtain ⟨m, hm⟩ := distance_attained G H gap available
  exact source_separation (zero_weight_same_mu G H gap hg m (hm.trans hzero))

end MuAlignment
