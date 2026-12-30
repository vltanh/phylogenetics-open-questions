module

public import TransversalSTAR.Projection

@[expose] public section
namespace TransversalSTAR

open scoped BigOperators

theorem skip_pair_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (x : σ → ℝ) (i j : σ) (hij : i ≠ j) :
    skipPair x i j = ∏ s, if s = i ∨ s = j then 1 else x s := by
  unfold skipPair
  rw [Finset.card_filter]
  let z (s : σ) : ℕ := if x s = 0 then 1 else 0
  by_cases h : ∃ s, s ≠ i ∧ s ≠ j ∧ x s = 0
  · obtain ⟨s, hi, hj, hs⟩ := h
    have hlt : z i + z j < ∑ a, z a := by
      let f (a : σ) := if a = i ∨ a = j then z a else 0
      have hf : (∑ a, f a) = z i + z j := by
        rw [Fintype.sum_eq_add i j hij (fun a ha => by simp [f, ha.1, ha.2])]
        simp [f]
      rw [← hf]
      refine Finset.sum_lt_sum ?_ ⟨s, Finset.mem_univ s, ?_⟩
      · intro a _
        unfold f
        split <;> simp
      simp [f, z, hi, hj, hs]
    rw [ite_eq_left hlt]
    exact (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hi, hj, hs])).symm
  · have hn (a : σ) (hi : a ≠ i) (hj : a ≠ j) : x a ≠ 0 :=
      fun hz => h ⟨a, hi, hj, hz⟩
    have heq : (∑ a, z a) = z i + z j :=
      Fintype.sum_eq_add i j hij (fun a ha => by simp [z, hn a ha.1 ha.2])
    rw [ite_eq_right (not_lt_of_ge heq.le)]
    have hnz (s : σ) : nonzeroPart (x s) ≠ 0 := by
      by_cases hs : x s = 0 <;> simp [nonzeroPart, hs]
    rw [div_eq_iff (mul_ne_zero (hnz i) (hnz j))]
    let f (s : σ) := if s = i ∨ s = j then nonzeroPart (x s) else 1
    have hf : (∏ s, f s) = nonzeroPart (x i) * nonzeroPart (x j) := by
      rw [Fintype.prod_eq_mul i j hij (fun s hs => by simp [f, hs.1, hs.2])]
      simp [f]
    rw [← hf, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    by_cases ha : a = i ∨ a = j
    · simp [ha, f]
    have hz := hn a (fun e => ha (.inl e)) (fun e => ha (.inr e))
    simp [ha, f, nonzeroPart, hz]

theorem fast_avoid {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : σ → ℝ) (i j : σ) (hij : i ≠ j) :
    skipPair (fun s => 1 - p s) i j = avoidOthers p i j := by
  exact skip_pair_eq _ _ _ hij

private theorem sibling_bound {σ α : Type*} [Fintype σ] [DecidableEq α]
    (S : Finset α) (u : σ → α) :
    0 ≤ ind (∃ s, u s ∈ S) ∧ ind (∃ s, u s ∈ S) ≤ ((S ∩ selected u).card : ℝ) := by
  classical
  by_cases h : ∃ s, u s ∈ S
  · obtain ⟨s, hs⟩ := h
    have hc : 1 ≤ (S ∩ selected u).card :=
      Finset.card_pos.mpr ⟨u s, Finset.mem_inter.mpr ⟨hs, mem_selected u s⟩⟩
    have h' : ∃ s, u s ∈ S := ⟨s, hs⟩
    simp only [ind, ite_eq_left h', zero_le_one, true_and]
    exact_mod_cast hc
  simp [ind, h]

theorem pruned_range {σ α : Type*} [Fintype σ] [DecidableEq α]
    (u : σ → α) (i j : σ) (hne : u i ≠ u j) (T : Tree α) (hv : T.Valid)
    (hi : u i ∈ T.leaves) (hj : u j ∈ T.leaves) :
    0 ≤ prunedDepth u i j T ∧
    prunedDepth u i j T + 2 ≤ ((T.leaves ∩ selected u).card : ℝ) := by
  induction T with
  | leaf a =>
    simp only [Tree.leaves, Finset.mem_singleton] at hi hj
    exact (hne (hi.trans hj.symm)).elim
  | fork l r ihl ihr =>
    rcases hv with ⟨hl, hr, hd⟩
    have he : ((Tree.fork l r).leaves ∩ selected u).card =
        (l.leaves ∩ selected u).card + (r.leaves ∩ selected u).card := by
      rw [Tree.leaves, Finset.union_inter_distrib_right]
      apply Finset.card_union_of_disjoint
      exact Finset.disjoint_left.mpr (fun _ a b =>
        Finset.disjoint_left.mp hd (Finset.mem_inter.mp a).1 (Finset.mem_inter.mp b).1)
    rw [prunedDepth]
    split
    · next h =>
      have h' := ihl hl h.1 h.2
      have h'' := sibling_bound r.leaves u
      rw [he, Nat.cast_add]
      exact ⟨add_nonneg h'.1 h''.1, by linarith [h'.2, h''.2]⟩
    split
    · next h =>
      have h' := ihr hr h.1 h.2
      have h'' := sibling_bound l.leaves u
      rw [he, Nat.cast_add]
      exact ⟨add_nonneg h'.1 h''.1, by linarith [h'.2, h''.2]⟩
    have hsub : ({u i, u j} : Finset α) ⊆ (Tree.fork l r).leaves ∩ selected u := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hi, mem_selected u i⟩
      · exact Finset.mem_inter.mpr ⟨hj, mem_selected u j⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    rw [zero_add]
    exact ⟨le_rfl, by exact_mod_cast hc⟩

theorem star_range {σ α : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] (q : σ → α → ℝ) (hq : ∀ s, ∑ a, q s a = 1)
    (hn : ∀ s a, 0 ≤ q s a) (T : Tree α) (hv : T.Valid) (i j : σ) (hij : i ≠ j)
    (hs : ∀ u, jointWeight q u ≠ 0 → u i ≠ u j ∧ u i ∈ T.leaves ∧ u j ∈ T.leaves) :
    4 ≤ projectedSTAR q T i j ∧ projectedSTAR q T i j ≤ 2 * Fintype.card σ := by
  let d (u : σ → α) := 2 * ((Fintype.card σ : ℝ) - prunedDepth u i j T)
  have hlow (u : σ → α) : jointWeight q u * 4 ≤ jointWeight q u * d u ∧
      jointWeight q u * d u ≤ jointWeight q u * (2 * Fintype.card σ) := by
    by_cases hu : jointWeight q u = 0
    · simp [hu]
    obtain ⟨hne, hi, hj⟩ := hs u hu
    obtain ⟨hmin, hmax⟩ := pruned_range u i j hne T hv hi hj
    have hc : (T.leaves ∩ selected u).card ≤ Fintype.card σ := by
      refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
      exact Finset.card_image_le.trans_eq Finset.card_univ
    have ha : ((T.leaves ∩ selected u).card : ℝ) ≤ Fintype.card σ := by exact_mod_cast hc
    unfold d
    constructor <;> apply mul_le_mul_of_nonneg_left _ (joint_nonneg q hn u) <;> linarith
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun u _ => (hlow u).1)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun u _ => (hlow u).2)
  rw [← Finset.sum_mul, joint_mass q hq, one_mul] at hl hh
  rw [star_literal_average q hq T i j hij]
  simp_rw [depth_after_literal_pruning]
  exact ⟨hl,hh⟩

end TransversalSTAR
