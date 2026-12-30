module

public import StarGuide.Encoding
public import StarGuide.Main

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {t r n : ℕ}

theorem binary_within (G : Graph t r) (p : Guide t r) :
    withinSum p (binaryDistance G) = 2 * leafPairCount t r + 2 * badCount G p := by
  have hp (b : Fin t) (i j : Fin r) :
      (if i = j then 0 else binaryDistance G (p (some (b,i))) (p (some (b,j)))) =
        (if i = j then 0 else 2) +
        2 * (if i = j then 0 else missing G (p (some (b,i))) (p (some (b,j)))) := by
    by_cases h : i = j
    · simp [h]
    · simp [h,binaryDistance,leaf_distinct p b h]
  unfold badCount withinSum
  simp_rw [hp,sum_add_distrib,← mul_sum]
  rw [total_offdiag_const]
  ring

theorem binary_spokes (G : Graph t r) (p : Guide t r) :
    spokeSum p (binaryDistance G) =
      2 * leafCount t r + 2 * ∑ x : Node t r, missing G (p none) x := by
  have hp (v : Vertex t r) :
      binaryDistance G (p none) (p (some v)) = 2 + 2 * missing G (p none) (p (some v)) := by
    simp [binaryDistance]
  have hz : missing G (p none) (p none) = 0 := by
    cases p none <;> simp [missing]
  have h := Equiv.sum_comp p (missing G (p none))
  rw [Fintype.sum_option,hz,zero_add] at h
  unfold spokeSum
  simp_rw [hp,sum_add_distrib,← mul_sum]
  rw [h]
  simp [leafCount]
  ring

theorem binary_hub (G : Graph t r) (s : Equiv.Perm (Vertex t r)) :
    guideScore (hubGuide s) (binaryDistance G) =
      binaryBase t r + 2 * badCount G (hubGuide s) := by
  rw [guideScore,binary_spokes,binary_within]
  have hz : (∑ x : Node t r, missing G ((hubGuide s) none) x) = 0 := by
    simp [hubGuide,missing]
  rw [hz]
  unfold binaryBase
  ring

theorem count_misses (G : Graph t r) (u : Vertex t r) :
    ∑ x : Node t r, missing G (some u) x = ((misses G u).card : ℤ) := by
  rw [Fintype.sum_option]
  simp only [missing, zero_add]
  rw [sum_boole]
  congr 2
  ext v
  simp [misses,mem_selected]

theorem binary_gap (ht : 2 ≤ t) (hr : 3 ≤ r) :
    2 * leafPairCount t r < 4 * communicationWeight t r * r := by
  have ht' : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr
  have hn : 2 * (r : ℤ) ≤ leafCount t r := by
    unfold leafCount
    nlinarith
  unfold communicationWeight leafPairCount
  nlinarith [mul_le_mul_of_nonneg_right hn (show (0 : ℤ) ≤ r by omega)]

theorem binary_center {G : Graph t r} (ht : 2 ≤ t) (hr : 3 ≤ r)
    (hs : sparse G) (s : Equiv.Perm (Vertex t r)) (p : Guide t r) (hp : p none ≠ none) :
    guideScore (hubGuide s) (binaryDistance G) < guideScore p (binaryDistance G) := by
  rw [binary_hub,guideScore,binary_within,binary_spokes]
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists.mp hp
  rw [← hv,count_misses]
  have hh := (bad_count_bounds G (hubGuide s)).2
  have hl := (bad_count_bounds G p).1
  have hg := binary_gap ht hr
  have hnv : (r : ℤ) ≤ (misses G v).card := by exact_mod_cast hs v
  have hm := mul_le_mul_of_nonneg_left hnv (parameter_bounds ht hr).2.1
  unfold binaryBase
  linarith

theorem positive_weight (ht : 2 ≤ t) (hr : 3 ≤ r) : 0 < communicationWeight t r := by
  have ht' : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr
  unfold communicationWeight leafCount
  nlinarith

theorem strict_spoke (p : Guide t r) (hc : 0 < communicationWeight t r)
    {f g : Node t r → Node t r → ℤ} (h : ∀ x y, f x y ≤ g x y)
    (v : Vertex t r) (hv : f (p none) (p (some v)) < g (p none) (p (some v))) :
    guideScore p f < guideScore p g := by
  have h' : spokeSum p f < spokeSum p g :=
    sum_lt_sum (fun u _ => h _ _) ⟨v, mem_univ v, hv⟩
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h' (by positivity)) (within_mono p h)

theorem best_zero_ungapped (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r)
    (A : Placement (Node t r) n) {w : Words (Node t r) n}
    {d : ℕ} (hw : apart d w) (hz : w (p none) = ∅) (h : bestBits p A w) :
    ∀ x, A.col x = A.col (p none) := by
  intro x
  obtain ⟨_ | v, rfl⟩ := p.surjective x
  · rfl
  symm
  apply zero_stem A w _ _ hz
  by_contra! hv
  have hlt := strict_spoke p (positive_weight ht hr)
    (fun x y => aligned_lower A w x y hw) v hv
  have hc := h p (packed _ _)
  have hm : unitCost (packed _ _) w = ham w := by
    funext u v
    exact packed_eq w u v
  unfold bitScore at hc
  rw [hm] at hc
  exact not_le.mpr hlt hc

theorem bit_lower (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r)
    (A : Placement (Node t r) n) {w : Words (Node t r) n} {d : ℕ} (hw : apart d w) :
    guideScore p (ham w) ≤ bitScore p A w := by
  exact guideScore_mono p (positive_weight ht hr).le (fun x y => aligned_lower A w x y hw)

theorem unshifted_score (p : Guide t r) (A : Placement (Node t r) n)
    (w : Words (Node t r) n) (h : ∀ x, A.col x = A.col none) :
    bitScore p A w = guideScore p (ham w) := by
  have he : unitCost A w = ham w := by
    funext x y
    exact ungapped_eq A w x y ((h x).trans (h y).symm)
  rw [bitScore,he]

variable {X J : Type}

theorem normalize_binary {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) (hr : 3 ≤ r)
    (e : X ⊕ J ≃ Fin n) (p : Guide t r) (A : Placement (Node t r) (2 * n)) :
    ∃ s : Equiv.Perm (Vertex t r), binaryBase t r + 2 * badCount (lineGraph P) (hubGuide s) ≤
      bitScore p A (encode P e) := by
  have hl := bit_lower (by omega) hr p A (encode_apart P e)
  rw [ham_encode] at hl
  by_cases hp : p none = none
  · refine ⟨p.removeNone,?_⟩
    rw [← binary_hub, ← fixed_hub_optionCongr p hp]
    exact hl
  · refine ⟨Equiv.refl _,?_⟩
    rw [← binary_hub]
    exact (binary_center (by omega) hr (line_sparse hb ht) _ p hp).le.trans hl

theorem binary_threshold {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) (hr : 3 ≤ r)
    (e : X ⊕ J ≃ Fin n) (z : ℤ) :
    (∃ p : Guide t r, ∃ A : Placement (Node t r) (2 * n),
      bitScore p A (encode P e) ≤ binaryBase t r + 2 * z) ↔
      ∃ s : Equiv.Perm (Vertex t r), badCount (lineGraph P) (hubGuide s) ≤ z := by
  constructor
  · rintro ⟨p,A,h⟩
    obtain ⟨s,hs⟩ := normalize_binary hb ht hr e p A
    exact ⟨s, by omega⟩
  · rintro ⟨s,hs⟩
    refine ⟨hubGuide s, packed _ _, ?_⟩
    rw [unshifted_score _ _ _ (fun _ => rfl),ham_encode,binary_hub]
    omega

theorem best_binary_iff {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) (hr : 3 ≤ r)
    (e : X ⊕ J ≃ Fin n) (p : Guide t r) (A : Placement (Node t r) (2 * n)) :
    bestBits p A (encode P e) ↔
      p none = none ∧ (∀ x, A.col x = A.col none) ∧
      ∀ s : Equiv.Perm (Vertex t r),
        badCount (lineGraph P) p ≤ badCount (lineGraph P) (hubGuide s) := by
  have ht' : 2 ≤ t := by omega
  constructor
  · intro h
    have hp : p none = none := by
      by_contra hn
      have hl := bit_lower ht' hr p A (encode_apart P e)
      have hc := h (hubGuide (Equiv.refl _)) (packed _ _)
      rw [unshifted_score _ (packed _ _) _ (fun _ => rfl), ham_encode] at hc
      rw [ham_encode] at hl
      exact not_le.mpr (binary_center ht' hr (line_sparse hb ht) _ p hn) (hl.trans hc)
    have hu := best_zero_ungapped ht' hr p A (encode_apart P e) (by rw [hp]; rfl) h
    rw [hp] at hu
    refine ⟨hp,hu,fun s => ?_⟩
    have hc := h (hubGuide s) (packed _ _)
    rw [unshifted_score _ _ _ hu, unshifted_score _ _ _ (fun _ => rfl),
        ham_encode, fixed_hub_optionCongr p hp, binary_hub, binary_hub] at hc
    rw [fixed_hub_optionCongr p hp]
    omega
  · rintro ⟨hp,hu,hs⟩ q B
    obtain ⟨s,hm⟩ := normalize_binary hb ht hr e q B
    have hk := hs s
    rw [fixed_hub_optionCongr p hp] at hk
    rw [unshifted_score _ _ _ hu,ham_encode,fixed_hub_optionCongr p hp,binary_hub]
    omega

theorem binary_exists {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) (hr : 3 ≤ r)
    (e : X ⊕ J ≃ Fin n) :
    ∃ s : Equiv.Perm (Vertex t r), bestBits (hubGuide s) (packed _ _) (encode P e) := by
  obtain ⟨s,_,hmin⟩ := univ.exists_min_image
    (fun s => badCount (lineGraph P) (hubGuide s)) univ_nonempty
  exact ⟨s,(best_binary_iff hb ht hr e _ _).mpr ⟨rfl,fun _ => rfl,fun u => hmin u (mem_univ _)⟩⟩

theorem binary_factor {P : Board X J t r} (hb : balanced P) (ht : 3 ≤ t) (hr : 3 ≤ r)
    (e : X ⊕ J ≃ Fin n) :
    (∃ p : Guide t r, ∃ A : Placement (Node t r) (2 * n),
      bitScore p A (encode P e) ≤ binaryBase t r) ↔ HasCliqueFactor (lineGraph P) := by
  have he := binary_threshold hb ht hr e 0
  rw [mul_zero,add_zero] at he
  rw [he]
  constructor
  · rintro ⟨s,hs⟩
    have h := (bad_count_bounds (lineGraph P) (hubGuide s)).1
    exact ⟨s,(zero_bad_iff_clique_partition _ _).mp (le_antisymm hs h)⟩
  · rintro ⟨s,hs⟩
    exact ⟨s,((zero_bad_iff_clique_partition _ _).mpr hs).le⟩

end

end StarGuide
