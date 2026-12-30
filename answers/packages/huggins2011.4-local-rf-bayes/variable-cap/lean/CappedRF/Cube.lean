module

public import CappedRF.Defs

@[expose] public noncomputable section

namespace CappedRF

open scoped Classical BigOperators

private theorem triple_spec {d : ℕ} {j : Fin d} {a : Taxa d} :
    a ∈ triple j ↔ ∃ t, a = some (j, t) := by
  cases a with
  | none => simp [triple]
  | some value =>
    obtain ⟨k, t⟩ := value
    fin_cases t <;> simp [triple]

theorem cherry_subset {d : ℕ} (j : Fin d) (b : Bool) :
    cherry j b ⊆ triple j := by
  intro a ha
  rw [triple_spec]
  cases b <;> simp [cherry] at ha <;> obtain rfl | rfl := ha <;> exact ⟨_, rfl⟩

private theorem cherry_card {d : ℕ} (j : Fin d) (b : Bool) :
    (cherry j b).card = 2 := by
  cases b <;> simp [cherry, Finset.card_insert_of_notMem]

private theorem triple_card {d : ℕ} (j : Fin d) : (triple j).card = 3 := by
  simp [triple, Finset.card_insert_of_notMem]

private theorem leaf_cherry {d : ℕ} (j : Fin d) (b : Bool) :
    (some (j, 0) : Taxa d) ∈ cherry j b := by
  simp [cherry]

theorem cherry_eq_iff {d : ℕ} (j k : Fin d) (a b : Bool) :
    cherry j a = cherry k b ↔ j = k ∧ a = b := by
  constructor
  · intro e
    have he := leaf_cherry j a
    rw [e] at he
    obtain ⟨_, h⟩ := triple_spec.mp (cherry_subset k b he)
    have hk : j = k := (Prod.mk.inj (Option.some.inj h)).1
    subst k
    refine ⟨rfl, ?_⟩
    cases a <;> cases b
    · rfl
    · have h2 : (some (j, 2) : Taxa d) ∈ cherry j true := by rw [← e]; simp [cherry]
      simp [cherry] at h2
    · have h1 : (some (j, 1) : Taxa d) ∈ cherry j false := by rw [← e]; simp [cherry]
      simp [cherry] at h1
    · rfl
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem prefix_spec {d : ℕ} {j k : Fin d} {t : Fin 3} :
    (some (j, t) : Taxa d) ∈ backbonePrefix k ↔ j < k := by
  simp only [backbonePrefix, Finset.mem_insert, reduceCtorEq, false_or,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, triple_spec]
  constructor
  · rintro ⟨l, hl, t, h⟩
    obtain rfl : j = l := (Prod.mk.inj (Option.some.inj h)).1
    exact hl
  · exact fun h => ⟨j, h, t, rfl⟩

theorem cherry_not_backbone {d : ℕ} (j : Fin d) (b : Bool) :
    cherry j b ∉ backbone d := by
  simp only [backbone, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, not_or]
  constructor
  · rintro ⟨k, e⟩
    have hc := congrArg Finset.card e
    rw [triple_card, cherry_card] at hc
    omega
  · rintro ⟨k, _, e⟩
    have ha : (none : Taxa d) ∈ cherry j b := by rw [← e]; simp [backbonePrefix]
    simp [cherry] at ha

theorem cube_mem_cherry {d : ℕ} (j : Fin d) (b : Bool) (x : Assignment d) :
    cherry j b ∈ cube x ↔ x j = b := by
  simp only [cube, Finset.mem_union, cherry_not_backbone, false_or, Finset.mem_image,
    Finset.mem_univ, true_and, cherry_eq_iff, exists_eq_left]

private def Compatible {α : Type*} [DecidableEq α] (S T : Finset α) : Prop :=
  S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

private theorem compatible_symm {α : Type*} [DecidableEq α] {S T : Finset α}
    (h : Compatible S T) : Compatible T S := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

private theorem triple_disjoint {d : ℕ} {j k : Fin d} (h : j ≠ k) :
    Disjoint (triple j) (triple k) := by
  rw [Finset.disjoint_left]
  rintro a hj hk
  obtain ⟨t, rfl⟩ := triple_spec.mp hj
  obtain ⟨_, e⟩ := triple_spec.mp hk
  exact h (Prod.mk.inj (Option.some.inj e)).1

private theorem prefix_subset {d : ℕ} {j k : Fin d} (h : j ≤ k) :
    backbonePrefix j ⊆ backbonePrefix k := by
  intro a ha
  cases a with
  | none => simp [backbonePrefix]
  | some pair =>
    obtain ⟨l, t⟩ := pair
    exact prefix_spec.mpr (lt_of_lt_of_le (prefix_spec.mp ha) h)

private theorem site_prefix {d : ℕ} {S : Finset (Taxa d)} {j k : Fin d}
    (hs : S ⊆ triple j) : Compatible S (backbonePrefix k) := by
  by_cases h : j < k
  · exact Or.inl fun a ha => by
      obtain ⟨t, rfl⟩ := triple_spec.mp (hs ha)
      exact prefix_spec.mpr h
  · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun a ha hm => by
      obtain ⟨t, rfl⟩ := triple_spec.mp (hs ha)
      exact h (prefix_spec.mp hm)))

private theorem triple_injective {d : ℕ} :
    Function.Injective (triple (d := d)) := by
  intro j k h
  have hm : (some (j, 0) : Taxa d) ∈ triple j := triple_spec.mpr ⟨0, rfl⟩
  rw [h] at hm
  obtain ⟨_, he⟩ := triple_spec.mp hm
  exact (Prod.mk.inj (Option.some.inj he)).1

private theorem prefix_injective {d : ℕ} :
    Function.Injective (backbonePrefix (d := d)) := by
  intro j k e
  rcases lt_trichotomy j k with h | h | h
  · have hx : (some (j, 0) : Taxa d) ∈ backbonePrefix k := prefix_spec.mpr h
    rw [← e] at hx
    exact (lt_irrefl _ (prefix_spec.mp hx)).elim
  · exact h
  · have hx : (some (k, 0) : Taxa d) ∈ backbonePrefix j := prefix_spec.mpr h
    rw [e] at hx
    exact (lt_irrefl _ (prefix_spec.mp hx)).elim

private theorem prefix_card_bound {d : ℕ} (k : Fin d) (hk : 0 < k.val) :
    2 ≤ (backbonePrefix k).card := by
  let zero : Fin d := ⟨0, lt_trans hk k.isLt⟩
  exact Finset.one_lt_card.mpr ⟨none, by simp [backbonePrefix], some (zero,0),
    prefix_spec.mpr hk, by simp⟩

private theorem corner_cluster_form {d : ℕ} (x : Assignment d)
    (T : Finset (Taxa d)) (h : T ∈ cube x) :
    (∃ j, T = triple j) ∨ (∃ k : Fin d, 0 < k.val ∧ T = backbonePrefix k) ∨
      (∃ j, T = cherry j (x j)) := by
  simp only [cube, backbone, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    Finset.mem_filter, true_and, or_assoc] at h
  simpa only [eq_comm] using h

private theorem compatible_corner {d : ℕ} (x : Assignment d)
    {S T : Finset (Taxa d)} (hs : S ∈ cube x) (ht : T ∈ cube x) : Compatible S T := by
  rcases corner_cluster_form x S hs with ⟨j, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases corner_cluster_form x T ht with ⟨k, rfl⟩ | ⟨k, _, rfl⟩ | ⟨k, rfl⟩
  · by_cases h : j = k
    · exact Or.inl (h ▸ Finset.Subset.rfl)
    · exact Or.inr (Or.inr (triple_disjoint h))
  · exact site_prefix Finset.Subset.rfl
  · by_cases h : j = k
    · exact Or.inr (Or.inl (h ▸ cherry_subset j (x j)))
    · exact Or.inr (Or.inr ((triple_disjoint h).mono_right (cherry_subset k (x k))))
  · exact compatible_symm (site_prefix Finset.Subset.rfl)
  · rcases le_total j k with h | h
    · exact Or.inl (prefix_subset h)
    · exact Or.inr (Or.inl (prefix_subset h))
  · exact compatible_symm (site_prefix (cherry_subset k (x k)))
  · by_cases h : j = k
    · exact Or.inl (h ▸ cherry_subset j (x j))
    · exact Or.inr (Or.inr ((triple_disjoint h).mono_left (cherry_subset j (x j))))
  · exact site_prefix (cherry_subset j (x j))
  · by_cases h : j = k
    · exact Or.inl (h ▸ Finset.Subset.rfl)
    · exact Or.inr (Or.inr ((triple_disjoint h).mono (cherry_subset j (x j)) (cherry_subset k (x k))))

theorem cornerBinary {d : ℕ} (hd : 0 < d) (x : Assignment d) :
    Binary (cube x) := by
  have triples_ne_prefixes : Disjoint (Finset.univ.image (triple (d := d)))
      ((Finset.univ.filter (fun k : Fin d => 0 < k.val)).image backbonePrefix) := by
    rw [Finset.disjoint_left]
    intro S hS hP
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨k, _, e⟩ := Finset.mem_image.mp hP
    have h : (none : Taxa d) ∈ triple j := by rw [← e]; simp [backbonePrefix]
    simp [triple_spec] at h
  have cherries_ne_backbone : Disjoint (backbone d)
      (Finset.univ.image fun j => cherry j (x j)) := by
    rw [Finset.disjoint_left]
    intro S hS hP
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hP
    exact cherry_not_backbone j (x j) hS
  have hcount : (Finset.univ.filter fun k : Fin d => 0 < k.val).card = d - 1 := by
    let zero : Fin d := ⟨0, hd⟩
    have e : (Finset.univ.filter fun k : Fin d => 0 < k.val) = Finset.univ.erase zero := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      simp [zero, Fin.ext_iff, Nat.pos_iff_ne_zero]
    rw [e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨?_, fun S hs T ht => compatible_corner x hs ht⟩, ?_⟩
  · intro S hS
    rcases corner_cluster_form x S hS with ⟨j, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨by simp [triple_card], ?_⟩
      intro e
      have h : (none : Taxa d) ∈ triple j := by rw [e]; simp
      simp [triple_spec] at h
    · refine ⟨prefix_card_bound k hk, ?_⟩
      intro e
      have h : (some (k, 0) : Taxa d) ∈ backbonePrefix k := by rw [e]; simp
      exact lt_irrefl _ (prefix_spec.mp h)
    · refine ⟨by simp [cherry_card], ?_⟩
      intro e
      have h : (none : Taxa d) ∈ cherry j (x j) := by rw [e]; simp
      have hm := cherry_subset j (x j) h
      simp [triple_spec] at hm
  · rw [cube, Finset.card_union_of_disjoint cherries_ne_backbone, backbone,
      Finset.card_union_of_disjoint triples_ne_prefixes, Finset.card_image_of_injective _ triple_injective,
      Finset.card_image_of_injective _ prefix_injective,
      Finset.card_image_of_injective _ (fun j k e => ((cherry_eq_iff j k (x j) (x k)).mp e).1),
      hcount]
    simp [Taxa, Fintype.card_option, Fintype.card_prod]
    omega

theorem cherries_exclusive {d : ℕ} {T : Family d} (hT : Hierarchy T) (j : Fin d) :
    cherry j true ∈ T → cherry j false ∉ T := by
  intro ht hf
  rcases hT.2 _ ht _ hf with h | h | h
  · have hm : (some (j, 1) : Taxa d) ∈ cherry j false := h (by simp [cherry])
    simp [cherry] at hm
  · have hm : (some (j, 2) : Taxa d) ∈ cherry j true := h (by simp [cherry])
    simp [cherry] at hm
  · exact Finset.disjoint_left.mp h (leaf_cherry j true) (leaf_cherry j false)

private theorem difference {d : ℕ} (a x : Assignment d) :
    cube x \ cube a =
      (Finset.univ.filter fun j => x j ≠ a j).image (fun j => cherry j (x j)) := by
  ext S
  constructor
  · rintro h
    obtain ⟨hx, ha⟩ := Finset.mem_sdiff.mp h
    rcases Finset.mem_union.mp hx with hb | hv
    · exact (ha (Finset.mem_union_left _ hb)).elim
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa [eq_comm] using (mt (cube_mem_cherry j (x j) a).mpr ha)
  · rintro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_sdiff.mpr ⟨(cube_mem_cherry j (x j) x).mpr rfl,
      mt (cube_mem_cherry j (x j) a).mp (Ne.symm (Finset.mem_filter.mp hj).2)⟩

private theorem corner_sdiff_card {d : ℕ} (a x : Assignment d) :
    (cube x \ cube a).card = (Finset.univ.filter fun j => x j ≠ a j).card := by
  rw [difference]
  exact Finset.card_image_of_injective _ (fun j k e => ((cherry_eq_iff j k (x j) (x k)).mp e).1)

theorem cornerDistance {d : ℕ} (a x : Assignment d) :
    rf (cube x) (cube a) = (d : ℤ) - dot a x := by
  rw [rf, corner_sdiff_card a x, corner_sdiff_card x a]
  have heq : (Finset.univ.filter fun j => a j ≠ x j) =
      (Finset.univ.filter fun j => x j ≠ a j) := by
    ext j
    simp [eq_comm]
  have hsign (j : Fin d) :
      sign (a j) * sign (x j) = 1 - 2 * (if x j ≠ a j then 1 else 0) := by
    cases a j <;> cases x j <;> simp [sign]
  rw [heq]
  simp only [dot, hsign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

end CappedRF
