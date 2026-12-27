module

public import BlobLevels.Grid

@[expose] public noncomputable section

open BlobLevels Finset
open scoped Classical

namespace BlobLevelsProof

lemma suffix_cost_recurrence (rows cols i j : ℕ)
    (cost : ℕ → ℕ → WithTop ℝ) (hi : i < rows) (hj : j < cols) :
    suffixCost rows cols i j cost =
      min (cost i j) (min (suffixCost rows cols (i+1) j cost)
        (suffixCost rows cols i (j+1) cost)) := by
  have le (a b x y : ℕ) (hx : a ≤ x ∧ x < rows) (hy : b ≤ y ∧ y < cols) :
      suffixCost rows cols a b cost ≤ cost x y :=
    (inf_le (mem_Ico.mpr hx)).trans (inf_le (mem_Ico.mpr hy))
  refine le_antisymm (le_min (le i j i j ⟨le_rfl,hi⟩ ⟨le_rfl,hj⟩) (le_min ?_ ?_)) ?_
  · refine Finset.le_inf fun x hx => Finset.le_inf fun y hy => le _ _ _ _ ?_ (mem_Ico.mp hy)
    have := mem_Ico.mp hx
    omega
  · refine Finset.le_inf fun x hx => Finset.le_inf fun y hy => le _ _ _ _ (mem_Ico.mp hx) ?_
    have := mem_Ico.mp hy
    omega
  refine Finset.le_inf fun x hx => Finset.le_inf fun y hy => ?_
  have hx' := mem_Ico.mp hx
  have hy' := mem_Ico.mp hy
  by_cases h : i < x
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (le _ _ _ _ ⟨h,hx'.2⟩ hy'))
  by_cases h' : j < y
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (le _ _ _ _ hx' ⟨h',hy'.2⟩))
  rw [show x = i by omega,show y = j by omega]
  exact min_le_left _ _

lemma schedule_grid (g : Grid) (late : Bool) (bs : List Batch)
    (hg : ∀ b ∈ bs, g.covers b) (us : List Levels) (r : ℝ)
    (hs : Schedule late (0,0) bs us r) :
    Schedule late (0,0) bs (us.map g.snap) r ∧
      ∀ u ∈ us.map g.snap, u ∈ g.states := by
  have aux {xs : List Batch} {vs : List Levels} {t : ℝ} {z w : Levels}
      (ha : Schedule late z xs vs t) (hcov : ∀ b ∈ xs, g.covers b) (h : w ≤ g.snap z) :
      Schedule late w xs (vs.map g.snap) t := by
    induction ha generalizing w with
    | nil => exact .nil _
    | @cons z u b bs us r hz hu hs ih =>
      have hb := hcov b List.mem_cons_self
      rw [List.map_cons,← snap_risk _ _ late _ hb hu]
      exact .cons (h.trans (snap_mono g hz)) (snap_permits hb hu)
        (ih (fun b' h' => hcov _ (List.mem_cons_of_mem _ h')) le_rfl)
  have h0 : ((0:ℝ),(0:ℝ)) ≤ g.snap (0,0) := by
    exact ⟨sub_nonneg.mpr (g.comp.interior _ (floor_mem g.comp (1-0))).2.le,
      (g.beta.interior _ (floor_mem g.beta 0)).1.le⟩
  refine ⟨aux hs hg h0,?_⟩
  intro u hu
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
  exact snap_state g v

lemma grid_lower {g : Grid} {late : Bool} {bs : List Batch} {z : Levels}
    {us : List Levels} {r : ℝ} (hs : Schedule late z bs us r)
    (hu : ∀ u ∈ us, u ∈ g.states) : optimal g late bs z ≤ r := by
  induction hs with
  | nil => simp [optimal]
  | @cons z u b bs us r hz hv hs ih =>
    have hmem : u ∈ allowed g z b := mem_filter.mpr ⟨hu u List.mem_cons_self,hz,hv⟩
    rw [optimal,WithTop.coe_add]
    exact (inf_le hmem).trans (add_le_add le_rfl
      (ih (fun _ ht => hu _ (List.mem_cons_of_mem _ ht))))

lemma attained (g : Grid) (late : Bool) (bs : List Batch) (z : Levels)
    (h : optimal g late bs z ≠ ⊤) :
    ∃ us r, Schedule late z bs us r ∧ optimal g late bs z = r := by
  induction bs generalizing z with
  | nil => exact ⟨[],0,.nil _,by simp [optimal]⟩
  | cons b bs ih =>
    rw [optimal] at h ⊢
    have hn : (allowed g z b).Nonempty := by
      by_contra! hn
      simp [hn] at h
    obtain ⟨u,hu,he⟩ := exists_mem_eq_inf _ hn
      (fun u => ↑(b.risk late u) + optimal g late bs u)
    rw [he] at h ⊢
    obtain ⟨us,r,hs,hr⟩ := ih u (by intro ht; simp [ht] at h)
    obtain ⟨_,hz,hb⟩ := mem_filter.mp hu
    exact ⟨u :: us,_,.cons hz hb hs,by rw [hr,WithTop.coe_add]⟩

lemma optimal_schedule (g : Grid) (late : Bool) (bs : List Batch)
    (hg : ∀ b ∈ bs, g.covers b) (us : List Levels) (r : ℝ)
    (hs : Schedule late (0,0) bs us r) :
    ∃ vs v, Schedule late (0,0) bs vs v ∧ (∀ u ∈ vs, u ∈ g.states) ∧
      optimal g late bs (0,0) = v ∧
      ∀ ws w, Schedule late (0,0) bs ws w → v ≤ w := by
  have hmin (ws w) (hw : Schedule late (0,0) bs ws w) : optimal g late bs (0,0) ≤ w := by
    obtain ⟨ha,hb⟩ := schedule_grid g late bs hg ws w hw
    exact grid_lower ha hb
  obtain ⟨vs,v,hv,he⟩ := attained g late bs (0,0) (ne_of_lt
    (lt_of_le_of_lt (hmin us r hs) (WithTop.coe_lt_top r)))
  obtain ⟨hvs,hgrid⟩ := schedule_grid g late bs hg vs v hv
  exact ⟨vs.map g.snap,v,hvs,hgrid,he,fun ws w hw => WithTop.coe_le_coe.mp (he ▸ hmin ws w hw)⟩

lemma indexed_transition (g : Grid) (late : Bool) (b : Batch) (bs : List Batch)
    (rows cols i j : ℕ) (A B : ℕ → ℝ)
    (ha : StrictMonoOn A (Set.Iio rows)) (hb : StrictMonoOn B (Set.Iio cols))
    (hi : i < rows) (hj : j < cols)
    (hgrid : ∀ z, z ∈ g.states ↔ ∃ a < rows, ∃ c < cols, z = (A a, B c)) :
    optimal g late (b :: bs) (A i,B j) = suffixCost rows cols i j
      (fun a c => if b.permits (A a,B c) then
        ↑(b.risk late (A a,B c)) + optimal g late bs (A a,B c) else ⊤) := by
  rw [optimal,suffixCost]
  refine le_antisymm (Finset.le_inf fun a h => Finset.le_inf fun c k => ?_)
    (Finset.le_inf fun z hz => ?_)
  · obtain ⟨hi',ha'⟩ := mem_Ico.mp h
    obtain ⟨hj',hb'⟩ := mem_Ico.mp k
    split
    · refine inf_le (b := (A a,B c)) (mem_filter.mpr ⟨(hgrid _).mpr
        ⟨a,ha',c,hb',rfl⟩,?_,‹_›⟩)
      exact ⟨ha.monotoneOn hi ha' hi',hb.monotoneOn hj hb' hj'⟩
    exact le_top
  obtain ⟨hg,hu,hp⟩ := mem_filter.mp hz
  obtain ⟨a,ha',c,hb',rfl⟩ := (hgrid z).mp hg
  have hia : i ≤ a := le_of_not_gt fun h => hu.1.not_gt (ha ha' hi h)
  have hjc : j ≤ c := le_of_not_gt fun h => hu.2.not_gt (hb hb' hj h)
  apply le_trans (inf_le (mem_Ico.mpr ⟨hia,ha'⟩))
  apply le_trans (inf_le (mem_Ico.mpr ⟨hjc,hb'⟩))
  rw [ite_eq_left hp]

end BlobLevelsProof
