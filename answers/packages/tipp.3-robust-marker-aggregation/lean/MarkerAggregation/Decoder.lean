module

public import MarkerAggregation.Main

@[expose] public section

namespace MarkerAggregation

open Finset

variable {T G : Type*} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]

/-- Lemma 6(a): multiplying exact profile ratios along a taxon/marker path
telescopes to the endpoint abundance ratio. -/
theorem path_product_exact (S : G → Finset T) (x : T → ℝ) (hx : Positive x)
    {a b : T} (p : MarkerPath S a b) :
    MarkerPath.product (encode S x) p = x a / x b := by
  induction p with
  | @nil a =>
    change (1 : ℝ) = x a / x a
    exact (div_self (ne_of_gt (hx a))).symm
  | @cons a b c g ha hb tail ih =>
    have hab : a ∈ S g ∧ b ∈ S g := ⟨ha, hb⟩
    simp only [MarkerPath.product, encode, localProfile, if_pos hab]
    rw [ih]
    field_simp [ne_of_gt (hx b), ne_of_gt (hx c)] <;> ring

theorem path_product_congr (S : G → Finset T) (u v : G → T → T → ℝ)
    {a b : T} (p : MarkerPath S a b)
    (h : ∀ g ∈ p.markers, u g = v g) :
    MarkerPath.product u p = MarkerPath.product v p := by
  revert h
  induction p with
  | nil => intro _; rfl
  | cons g ha hb tail ih =>
    intro h
    have hg := h g (by simp [MarkerPath.markers])
    have ht : ∀ k ∈ tail.markers, u k = v k := by
      intro k hk
      exact h k (by simp [MarkerPath.markers, hk])
    simp only [MarkerPath.product, hg, ih ht]

/-- Lemma 6(b): disjoint marker sets charge each contaminated path to a
different bad marker. This counts genes, not pairwise ratios. -/
theorem contaminated_paths_le {I : Type*} [Fintype I] [DecidableEq I]
    (sets : I → Finset G) (hdis : ∀ i j, i ≠ j → Disjoint (sets i) (sets j))
    (B : Finset G) :
    (univ.filter (fun i => ∃ g ∈ sets i, g ∈ B)).card ≤ B.card := by
  classical
  let C := univ.filter (fun i => ∃ g ∈ sets i, g ∈ B)
  have witness (i : ↥C) : ∃ g, g ∈ sets i.val ∧ g ∈ B :=
    (mem_filter.mp i.property).2
  let f : ↥C → ↥B := fun i =>
    ⟨Classical.choose (witness i), (Classical.choose_spec (witness i)).2⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hg := (Classical.choose_spec (witness i)).1
    have hk := (Classical.choose_spec (witness j)).1
    have he : Classical.choose (witness i) = Classical.choose (witness j) :=
      congrArg Subtype.val hij
    exact Finset.disjoint_left.mp (hdis i.val j.val hne) hg (he.symm ▸ hk)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  exact hc

theorem majority_unique {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (x y : ℝ) (hx : IsMajority v x) (hy : IsMajority v y) : x = y := by
  classical
  by_contra hne
  let A := univ.filter (fun i => v i = x)
  let B := univ.filter (fun i => v i = y)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hc : A.card + B.card ≤ Fintype.card I := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_univ _
  change Fintype.card I < 2 * A.card at hx
  change Fintype.card I < 2 * B.card at hy
  omega

theorem majorityValue_eq {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (x : ℝ) (hx : IsMajority v x) : majorityValue v = x := by
  classical
  have hex : ∃ y, IsMajority v y := ⟨x, hx⟩
  simp only [majorityValue, dif_pos hex]
  exact majority_unique v _ x (Classical.choose_spec hex) hx

/-- Theorem 7: the explicit path-certificate decoder tolerates r arbitrary
whole-marker replacements. Erased markers must be absent from certificates. -/
theorem decoder_correct (S : G → Finset T) (x : T → ℝ) (hx : Positive x)
    (z : G → T → T → ℝ) (B E : Finset G) (r : ℕ) (hB : B.card ≤ r)
    (hz : ∀ g, g ∉ B → g ∉ E → z g = encode S x g)
    {a b : T} (paths : Fin (2 * r + 1) → MarkerPath S a b)
    (hdis : ∀ i j, i ≠ j → Disjoint (paths i).markers (paths j).markers)
    (herase : ∀ i, Disjoint (paths i).markers E) :
    majorityValue (fun i => MarkerPath.product z (paths i)) = x a / x b := by
  classical
  let C := univ.filter (fun i : Fin (2 * r + 1) =>
    ∃ g ∈ (paths i).markers, g ∈ B)
  have hC : C.card ≤ r := (contaminated_paths_le
    (fun i => (paths i).markers) hdis B).trans hB
  let A := univ.filter (fun i : Fin (2 * r + 1) =>
    MarkerPath.product z (paths i) = x a / x b)
  have hsub : univ \ C ⊆ A := by
    intro i hi
    have hiC := (mem_sdiff.mp hi).2
    apply mem_filter.mpr
    refine ⟨mem_univ i, ?_⟩
    calc
      MarkerPath.product z (paths i) = MarkerPath.product (encode S x) (paths i) := by
        apply path_product_congr
        intro g hg
        apply hz g
        · intro hgB
          exact hiC (mem_filter.mpr ⟨mem_univ i, ⟨g, hg, hgB⟩⟩)
        · exact fun hgE => Finset.disjoint_left.mp (herase i) hg hgE
      _ = x a / x b := path_product_exact S x hx (paths i)
  have hc := Finset.card_le_card hsub
  have hd := Finset.card_sdiff_of_subset (Finset.subset_univ C)
  simp only [Finset.card_univ, Fintype.card_fin] at hc hd
  apply majorityValue_eq
  change Fintype.card (Fin (2 * r + 1)) < 2 * A.card
  rw [Fintype.card_fin]
  omega

/-- Corollary 8: normalizing the decoded ratios returns the desired composition. -/
theorem normalize_ratios (x : T → ℝ) (hx : Positive x) (root i : T) :
    normalized (fun j => x j / x root) i = normalized x i := by
  have sx : 0 < ∑ j, x j := Finset.sum_pos'
    (fun j _ => le_of_lt (hx j)) ⟨root, mem_univ root, hx root⟩
  simp only [normalized, ← Finset.sum_div]
  field_simp [ne_of_gt (hx root), ne_of_gt sx] <;> ring

end MarkerAggregation
