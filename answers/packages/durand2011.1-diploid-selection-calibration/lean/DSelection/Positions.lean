module

public import DSelection.PositionDefs
public import DSelection.FiniteLoci

@[expose] public section
namespace DSelection

lemma list_positions {α : Type} (l : List α) (f : α → ℝ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ i : Fin (l.length+1), f ((a::l).get i)) = _
    rw [Fin.sum_univ_succ,List.map_cons,List.sum_cons]
    exact congrArg (f a + ·) ih

lemma order_leaves (ps : List Trial) :
    (leaveOne ps).map Prod.fst = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [leaveOne,List.map_cons,List.map_map]
    exact congrArg (p :: ·) ih

lemma perm_deleted (ps : List Trial) (q : Trial × List Trial) (hq : q ∈ leaveOne ps) :
    ps.Perm (q.1 :: q.2) := by
  induction ps generalizing q with
  | nil => simp [leaveOne] at hq
  | cons p ps ih =>
    simp only [leaveOne,List.mem_cons,List.mem_map] at hq
    rcases hq with rfl|⟨t,ht,rfl⟩
    · exact List.Perm.refl _
    · exact ((ih t ht).cons p).trans (List.Perm.swap _ _ _)

lemma position_perm (ps : List Trial) (i : Slot ps) :
    ps.Perm (slotTrial ps i :: slotRest ps i) :=
  perm_deleted ps _ (List.get_mem (leaveOne ps) i)

theorem positional_difference (ps : List Trial) (i j : Slot ps) :
    slotE ps i - slotE ps j = (slotT ps i - slotT ps j) * slotK ps i j := by
  have eq := (position_perm ps i).symm.trans (position_perm ps j)
  have move (p : List Trial) (k : Trial) (r : List Trial) (h : p.Perm (k::r)) :
      reciprocalCount (p.map trialInfo) 1 =
      reciprocalCount (trialInfo k :: r.map trialInfo) 1 :=
    bernoulli_order_invariant _ _ (List.Perm.map _ h) _
  by_cases h : slotTrial ps i = slotTrial ps j
  · rw [h] at eq
    have t : slotE ps i = slotE ps j :=
      bernoulli_order_invariant _ _ (List.Perm.map _ eq.cons_inv) _
    rw [t,slotT,slotT,h,sub_self,sub_self,zero_mul]
  have mem : slotTrial ps j ∈ slotRest ps i := by
    have e : slotTrial ps j ∈ slotTrial ps i :: slotRest ps i :=
      eq.mem_iff.mpr (by simp)
    exact (List.mem_cons.mp e).resolve_left (Ne.symm h)
  let r := (slotRest ps i).erase (slotTrial ps j)
  have pi : (slotRest ps i).Perm (slotTrial ps j :: r) := List.perm_cons_erase mem
  have pj : (slotRest ps j).Perm (slotTrial ps i :: r) :=
    (eq.symm.trans ((pi.cons _).trans (List.Perm.swap _ _ _))).cons_inv
  rw [slotE,slotE,move _ _ _ pi,move _ _ _ pj]
  exact leave_one_out_difference _ _ _

theorem position_positive (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p)
    (i j : Slot ps) : 0 < slotE ps i ∧ 0 < slotK ps i j := by
  have ok (r : List Trial) (sub : ∀ p ∈ r, p ∈ slotRest ps i) :
      ∀ t ∈ r.map trialInfo, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have h := valid p ((position_perm ps i).mem_iff.mpr (List.mem_cons_of_mem _ (sub p hp)))
    exact ⟨add_nonneg h.1 h.2.1,h.2.2⟩
  exact ⟨(reciprocal_weights_positive _ (ok _ (fun _ h => h))).1,
    (reciprocal_weights_positive _ (ok _ (fun _ h => List.mem_of_mem_erase h))).2⟩


lemma trial_sum (ps : List Trial) (f : Trial → ℝ) :
    (∑ i, f (slotTrial ps i)) = (ps.map f).sum := by
  unfold slotTrial Slot
  rw [list_positions (leaveOne ps) (fun q => f q.1)]
  have t := congrArg (List.map f) (order_leaves ps)
  rw [List.map_map] at t
  exact congrArg List.sum t

lemma delta_recovery (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p) (i : Slot ps) :
    slotT ps i * slotD ps i = trialDelta (slotTrial ps i) := by
  rw [slotD]
  by_cases e : slotT ps i = 0
  · have t := valid _ ((position_perm ps i).mem_iff.mpr (List.mem_cons_self ..))
    rw [e,zero_mul]
    unfold slotT trialInfo at e
    unfold trialDelta
    linarith [t.1,t.2.1]
  exact mul_div_cancel₀ _ e

theorem position_total (ps : List Trial) :
    (∑ i, slotT ps i * slotE ps i) = 1 - noData ps := by
  exact (list_positions (leaveOne ps) (fun q =>
    trialInfo q.1 * reciprocalCount (q.2.map trialInfo) 1)).trans (informative_weight_sum ps)

theorem position_mean (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p) :
    sampledMean ps = (∑ i, slotT ps i * slotD ps i * slotE ps i) /
      (∑ i, slotT ps i * slotE ps i) := by
  simp only [sampled_mean_formula,position_total,delta_recovery ps valid]
  exact congrArg (· / (1 - noData ps)) (list_positions (leaveOne ps) (fun q =>
    trialDelta q.1 * reciprocalCount (q.2.map trialInfo) 1)).symm

theorem position_count (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p) :
    expectedCountContrast ps = (∑ i, slotT ps i * slotD ps i) / (∑ i, slotT ps i) := by
  have s1 := trial_sum ps Prod.fst
  have s2 := trial_sum ps Prod.snd
  rw [expectedCountContrast,contrast, ← s1, ← s2]
  simp only [delta_recovery ps valid,trialDelta,Finset.sum_sub_distrib]
  simp only [slotT,trialInfo,Finset.sum_add_distrib]

theorem positional_bias (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p)
    (info : ∃ p ∈ ps, 0 < trialInfo p) :
    sampledMean ps - expectedCountContrast ps =
      (∑ i, ∑ j, slotT ps i * slotT ps j * (slotD ps i - slotD ps j) *
        ((slotT ps i - slotT ps j) * slotK ps i j)) /
      (2 * (∑ i, slotT ps i) * (1 - noData ps)) := by
  have hZ := nonempty_conditioning_positive ps valid info
  have hT : 0 < ∑ i, slotT ps i := by
    unfold slotT
    rw [trial_sum ps trialInfo]
    obtain ⟨p,hp,h⟩ := info
    refine h.trans_le (List.single_le_sum ?_ _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact add_nonneg (valid q hq).1 (valid q hq).2.1
  rw [position_mean ps valid,position_count ps valid,
    pairwise_bias_identity _ _ _ hT.ne' (by rw [position_total]; exact hZ.ne'),
    position_total]
  simp only [positional_difference]

end DSelection
