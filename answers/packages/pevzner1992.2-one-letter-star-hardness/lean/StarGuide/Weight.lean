module

public import StarGuide.ExactCover

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {X J : Type} {t r n : ℕ} {P : Board X J t r} {x : X} {j : J}

theorem root_exists [Nonempty X] [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : regularTriples a) (hr : 3 ≤ r) {Q : Instance r X J}
    (hq : represents Q (extend r (pad r a))) :
    ∃ y k, rootEdge Q y k := by
  let i : Fin r := ⟨0,by omega⟩
  let i' : Fin r := ⟨1,by omega⟩
  obtain ⟨u⟩ := (inferInstance : Nonempty X)
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp ((regular_size ha).symm ▸ Fintype.card_pos : 0 < Fintype.card J)
  refine ⟨(i,.inl u), .inl (.inl (i', b)), ?_, ?_⟩
  · exact (right_count hq _).trans (extended_right (pad_uniform ha hr) _)
  · intro h
    have hm := (hq _ _).mpr h
    have he : i = i' := hm.1
    have := congrArg Fin.val he
    simp [i,i'] at this

theorem anchored_weight (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : X) (j : J)
    (u : Node t r) : (anchored P e x j u).card = 2 := by
  cases u with
  | none => simp [anchored,cross_ne]
  | some v => exact weight_two P e v

theorem anchored_apart (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : X) (j : J) :
    apart 2 (anchored P e x j) := by
  have even (u : Node t r) (i : Fin (2 * n)) (hi : i ∈ anchored P e x j u) :
      ∃ k, i.val = 2 * k := by
    cases u with
    | none =>
      simp [anchored] at hi
      rcases hi with rfl | rfl <;> exact ⟨_,rfl⟩
    | some v => exact encode_even P e (some v) hi
  refine ⟨fun u => (anchored_weight _ _ _ _ u).le, ?_⟩
  intro u v i hi k hk h
  obtain ⟨z,hz⟩ := even u i hi
  obtain ⟨y,hy⟩ := even v k hk
  omega

theorem anchored_coordinate (hb : balanced P) (e : X ⊕ J ≃ Fin n) (x : X) (j : J)
    (i : Fin (2 * n)) :
    (selected fun u => i ∈ anchored P e x j u).card ≤ r + 2 := by
  have h : (selected fun u => i ∈ anchored P e x j u) ⊆
      insert none (selected fun u => i ∈ encode P e u) := by
    rintro (_ | v) hu
    · exact mem_insert_self _ _
    · simp only [mem_selected,anchored] at hu
      exact mem_insert_of_mem (mem_selected.mpr hu)
  have hh := (card_le_card h).trans (card_insert_le _ _)
  have h' := coordinate_bound hb e i
  omega

theorem root_distance (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : X) (j : J)
    (v : Vertex t r) :
    ham (anchored P e x j) none (some v) =
      4 - 2 * ((mark (P.left v = x) : ℤ) + mark (P.right v = j)) := by
  rw [ham_formula,anchored_weight,anchored_weight,inter_comm,anchored,anchored,encode,pair_inter]
  simp

theorem ham_symm (w : Words X n) (u v : X) : ham w u v = ham w v u := by
  unfold ham
  ring

theorem leaf_distance (P : Board X J t r) (e : X ⊕ J ≃ Fin n) (x : X) (j : J)
    (u v : Vertex t r) :
    ham (anchored P e x j) (some u) (some v) = binaryDistance (lineGraph P) (some u) (some v) := by
  rw [← ham_encode P e]
  rfl

theorem root_bounds (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n) (v : Vertex t r) :
    2 ≤ ham (anchored P e x j) none (some v) ∧ ham (anchored P e x j) none (some v) ≤ 4 := by
  rw [root_distance]
  by_cases hl : P.left v = x
  · have hr : P.right v ≠ j := fun h => he.2 ⟨v,hl,h⟩
    simp [mark,hl,hr]
  · by_cases hr : P.right v = j <;> simp [mark,hl,hr]

theorem anchored_bounds (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    {u v : Node t r} (hu : u ≠ v) :
    2 ≤ ham (anchored P e x j) u v ∧ ham (anchored P e x j) u v ≤ 4 := by
  cases u with
  | none =>
    cases v with
    | none => exact False.elim (hu rfl)
    | some v => exact root_bounds he e v
  | some u =>
    cases v with
    | none =>
      rw [ham_symm]
      exact root_bounds he e u
    | some v =>
      rw [leaf_distance,binaryDistance,ite_eq_right hu]
      have hl := missing_nonneg (lineGraph P) (some u) (some v)
      have hh := missing_le_one (lineGraph P) (some u) (some v)
      omega

theorem anchored_distinct (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n) :
    Function.Injective (anchored P e x j) := by
  intro u v hh
  by_contra hu
  have h := (anchored_bounds he e hu).1
  simp [ham,hh] at h

theorem root_spokes (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (s : Equiv.Perm (Vertex t r)) :
    spokeSum (hubGuide s) (ham (anchored P e x j)) =
      4 * leafCount t r - 2 * (2 * (r : ℤ) + 1) := by
  have h₁ : ∑ v, (mark (P.left v = x) : ℤ) = r + 1 := by
    have h := hb.1 x
    rw [fiber,count_eq] at h
    exact_mod_cast h
  have h₂ : ∑ v, (mark (P.right v = j) : ℤ) = r := by
    have h := he.1
    rw [fiber,count_eq] at h
    exact_mod_cast h
  change ∑ v, ham (anchored P e x j) none (some (s v)) = _
  rw [Equiv.sum_comp s (fun v => ham (anchored P e x j) none (some v))]
  simp_rw [root_distance,sum_sub_distrib,← mul_sum,sum_add_distrib,h₁,h₂]
  simp [leafCount]
  ring

theorem other_spokes (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (p : Guide t r) (hp : p none ≠ none) :
    4 * leafCount t r - 2 * (2 * (r : ℤ) + 1) + 2 ≤ spokeSum p (ham (anchored P e x j)) := by
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists.mp hp
  have h : spokeSum p (binaryDistance (lineGraph P)) ≤ spokeSum p (ham (anchored P e x j)) := by
    apply sum_le_sum
    intro u _
    rw [← hv]
    cases p (some u) with
    | none =>
      rw [ham_symm]
      simpa [binaryDistance,missing] using (root_bounds he e v).1
    | some w => exact (leaf_distance P e x j v w).symm.le
  rw [binary_spokes, ← hv, count_misses] at h
  have hm : leafCount t r ≤ (↑(misses (lineGraph P) v).card : ℤ) + 2 * r := by
    unfold leafCount
    exact_mod_cast many_misses hb v
  omega

theorem root_score (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (s : Equiv.Perm (Vertex t r)) :
    guideScore (hubGuide s) (ham (anchored P e x j)) =
      rootBase t r + 2 * badCount (lineGraph P) (hubGuide s) := by
  have h : withinSum (hubGuide s) (ham (anchored P e x j)) =
      withinSum (hubGuide s) (binaryDistance (lineGraph P)) := by
    simp [withinSum,hubGuide,leaf_distance]
  rw [guideScore,h,binary_within,root_spokes hb he,rootBase]
  ring

theorem swap_center (p : Guide t r) : (zeroSwap p) none = none := by
  exact Equiv.swap_apply_right _ _

theorem swap_leaf (p : Guide t r) {u : Vertex t r} (h : p (some u) ≠ none) :
    (zeroSwap p) (some u) = p (some u) := by
  exact Equiv.swap_apply_of_ne_of_ne h (guide_distinct p u).symm

theorem swap_within {f : Node t r → Node t r → ℤ}
    (hf : ∀ {u v}, u ≠ v → 2 ≤ f u v ∧ f u v ≤ 4)
    (p : Guide t r) (hp : p none ≠ none) :
    withinSum (zeroSwap p) f ≤ withinSum p f + 4 * ((r : ℤ) - 1) := by
  have hpoint (b : Fin t) (i j : Fin r) :
      (if i = j then 0 else f (zeroSwap p (some (b,i))) (zeroSwap p (some (b,j)))) ≤
      (if i = j then 0 else f (p (some (b,i))) (p (some (b,j)))) +
      2 * (if i = j then 0 else
        hubIndicator (p (some (b,i))) + hubIndicator (p (some (b,j)))) := by
    by_cases hij : i = j
    · simp [hij]
    · have hlo := (hf (leaf_distinct p b hij)).1
      have hhi := (hf (leaf_distinct (zeroSwap p) b hij)).2
      simp only [ite_eq_right hij,hubIndicator]
      by_cases hi : p (some (b,i)) = none
      · rw [ite_eq_left hi]
        split_ifs <;> omega
      · rw [ite_eq_right hi]
        by_cases hj : p (some (b,j)) = none
        · rw [ite_eq_left hj]
          omega
        · rw [ite_eq_right hj, swap_leaf p hi, swap_leaf p hj]
          simp
  have hs := sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin t))) =>
    sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin r))) =>
      sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin r))) => hpoint b i j)))
  simp_rw [sum_add_distrib, ← mul_sum] at hs
  rw [endpoint_incidence (fun v : Vertex t r => hubIndicator (p (some v))),
    hub_leaf_count p hp] at hs
  change withinSum (zeroSwap p) f ≤ withinSum p f + 2 * (2 * ((r : ℤ) - 1) * 1) at hs
  linarith

theorem swap_improves (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r) (hp : p none ≠ none) :
    guideScore (zeroSwap p) (ham (anchored P e x j)) <
      guideScore p (ham (anchored P e x j)) := by
  have hs : spokeSum (zeroSwap p) (ham (anchored P e x j)) + 2 ≤
      spokeSum p (ham (anchored P e x j)) := by
    rw [fixed_hub_optionCongr _ (swap_center p),root_spokes hb he]
    exact other_spokes hb he e p hp
  have h₁ := mul_le_mul_of_nonneg_left hs (positive_weight ht hr).le
  have h₂ := swap_within (anchored_bounds he e) p hp
  have ht' : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr
  have h₃ : (r : ℤ) < communicationWeight t r := by
    unfold communicationWeight leafCount
    nlinarith
  unfold guideScore
  linarith

theorem root_normalize (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r) :
    ∃ s : Equiv.Perm (Vertex t r), rootBase t r + 2 * badCount (lineGraph P) (hubGuide s) ≤
      guideScore p (ham (anchored P e x j)) := by
  by_cases hp : p none = none
  · refine ⟨p.removeNone,?_⟩
    rw [← root_score hb he e,← fixed_hub_optionCongr p hp]
  · refine ⟨(zeroSwap p).removeNone,?_⟩
    rw [← root_score hb he e,← fixed_hub_optionCongr _ (swap_center p)]
    exact (swap_improves hb he e ht hr p hp).le

theorem best_root (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (ht : 2 ≤ t) (hr : 3 ≤ r) {p : Guide t r} {A : Placement (Node t r) (2 * n)}
    (ho : bestBits p A (anchored P e x j)) : p none = none := by
  by_contra hp
  have h := ho (zeroSwap p) (packed _ _)
  rw [unshifted_score _ (packed _ _) _ (fun _ => rfl)] at h
  have h' := bit_lower ht hr p A (anchored_apart P e x j)
  exact not_le.mpr (swap_improves hb he e ht hr p hp) (h'.trans h)

theorem root_threshold (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (z : ℤ) :
    (∃ p A, bitScore p A (anchored P e x j) ≤ rootBase t r + 2 * z) ↔
      ∃ s : Equiv.Perm (Vertex t r), badCount (lineGraph P) (hubGuide s) ≤ z := by
  constructor
  · rintro ⟨p,A,h⟩
    obtain ⟨s,hm⟩ := root_normalize hb he e ht hr p
    have h' := bit_lower ht hr p A (anchored_apart P e x j)
    exact ⟨s, by omega⟩
  · rintro ⟨s,hs⟩
    refine ⟨hubGuide s,packed _ _,?_⟩
    rw [unshifted_score _ _ _ (fun _ => rfl),root_score hb he]
    omega

theorem exact_anchored [Nonempty X] [Fintype X] [Fintype J] {a : X → J → Prop}
    (ha : regularTriples a) (hr : 3 ≤ r) {Q : Instance r X J}
    (hq : represents Q (extend r (pad r a))) {y k} (he : rootEdge Q y k)
    (e : Layers r X J ⊕ Ends r (Layers r X J) (Sets r J) ≃ Fin (slots r X J)) :
    (∃ p A, bitScore p A (anchored Q e y k) ≤ rootBase (blockCount r X J) r) ↔
      exactCover a := by
  have hu := pad_uniform ha hr
  have hb := extended_balanced hu hr hq
  have ht : 3 ≤ blockCount r X J := many_blocks hr
  have h₁ := root_threshold hb he e (by omega) hr 0
  have h₂ := binary_threshold hb ht hr e 0
  rw [mul_zero,add_zero] at h₁ h₂
  rw [h₁,← h₂]
  exact exact_binary ha hr hq e

theorem optimal_guide_iff (hb : balanced P) (he : rootEdge P x j) (e : X ⊕ J ≃ Fin n)
    (ht : 2 ≤ t) (hr : 3 ≤ r) (p : Guide t r) :
    (∃ A, bestBits p A (anchored P e x j)) ↔ p none = none ∧
      ∀ s : Equiv.Perm (Vertex t r),
        badCount (lineGraph P) p ≤ badCount (lineGraph P) (hubGuide s) := by
  constructor
  · rintro ⟨A,h⟩
    have hp := best_root hb he e ht hr h
    refine ⟨hp,fun s => ?_⟩
    have hc := (bit_lower ht hr p A (anchored_apart P e x j)).trans (h (hubGuide s) (packed _ _))
    rw [unshifted_score _ _ _ (fun _ => rfl),fixed_hub_optionCongr p hp,
      root_score hb he,root_score hb he] at hc
    rw [fixed_hub_optionCongr p hp]
    omega
  · rintro ⟨hp,h⟩
    refine ⟨packed _ _, fun q A => ?_⟩
    obtain ⟨s,hs⟩ := root_normalize hb he e ht hr q
    have h' := hs.trans (bit_lower ht hr q A (anchored_apart P e x j))
    have hu := h s
    rw [fixed_hub_optionCongr p hp] at hu
    rw [unshifted_score _ _ _ (fun _ => rfl),fixed_hub_optionCongr p hp,root_score hb he]
    omega

end

end StarGuide
