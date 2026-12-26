import DatedProjection.Projection
import DatedProjection.Selection
import DatedProjection.Heights

open scoped BigOperators
noncomputable section

namespace DatedProjection

/-- An affine coefficient with a uniform upper bound on the positive ray
cannot be positive. -/
theorem bounded_linear_coefficient (K δ : ℝ)
    (h : ∀ c : ℝ, 0 ≤ c → 2*c*δ ≤ K) : δ ≤ 0 := by
  by_contra hδ
  have hd : 0 < δ := lt_of_not_ge hδ
  let c : ℝ := (|K|+1)/(2*δ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hid : 2*c*δ = |K|+1 := by
    dsimp [c]
    field_simp [ne_of_gt hd]
    <;> ring
  have hk := h c hc
  rw [hid] at hk
  linarith [le_abs_self K]

/-- The CAT(0) squared-distance inequality and the exact ray formula
force concavity of the leaf-parent-time coordinate. -/
theorem ray_identity_concavity (s A B C D f g h : ℝ)
    (hray : ∀ c : ℝ, 0 ≤ c →
      A+c^2-2*c*f ≤
        (1-s)*(B+c^2-2*c*g)+s*(C+c^2-2*c*h)-s*(1-s)*D) :
    (1-s)*g+s*h ≤ f := by
  have hc := bounded_linear_coefficient ((1-s)*B+s*C-s*(1-s)*D-A)
      ((1-s)*g+s*h-f) (by
        intro c hc
        have hz := hray c hc
        nlinarith)
  linarith

theorem concave_coordinate_feasibility (s f0 f1 fs l0 l1 : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : (1-s)*f0+s*f1 ≤ fs) (h0 : l0 ≤ f0) (h1 : l1 ≤ f1) :
    (1-s)*l0+s*l1 ≤ fs := by
  have ha := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hs1)
  have hb := mul_le_mul_of_nonneg_left h1 hs0
  linarith

theorem product_geodesic_sq (s A B : ℝ) :
    (s*A)^2+(s*B)^2 = s^2*(A^2+B^2) := by
  ring

theorem product_distance_zero_dates (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (a^2+0) = a := by
  simpa using Real.sqrt_sq ha

theorem retraction_distance_to_fixed {X : Type*} [PseudoMetricSpace X]
    (R : X → X) (hR : ∀ x y, dist (R x) (R y) ≤ dist x y)
    (x u : X) (hu : R u = u) : dist (R x) u ≤ dist x u := by
  simpa only [hu] using hR x u

theorem retraction_objective {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (R : X → X) (hR : ∀ x y, dist (R x) (R y) ≤ dist x y)
    (x : X) (u : ι → X) (hu : ∀ i, R (u i) = u i)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Monotone (f i)) :
    (∑ i, f i (dist (R x) (u i))) ≤ ∑ i, f i (dist x (u i)) := by
  exact Finset.sum_le_sum fun i _ => hf i (retraction_distance_to_fixed R hR x (u i) (hu i))

theorem split_residual (x y a : ℝ) :
    max (x-a) 0 ^ 2 + max (y-a) 0 ^ 2 - max (min x y-a) 0 ^ 2 =
      max (max x y-a) 0 ^ 2 := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]; ring
  · rw [max_eq_left h,min_eq_right h]; ring

theorem span_nonnegative (a b s t : ℝ) (hab : a ≤ b) (hst : s ≤ t) :
    0 ≤ spanCost a b s ∧ spanCost a b s ≤ spanCost a b t := by
  unfold spanCost
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem charge_bound {α : Type*} [DecidableEq α] (S A B : Finset α) (w z : ℝ)
    (hw : 0 ≤ w) (hz : w ≤ z) :
    charge S B z - charge S (A ∩ B) z ≤ charge S (A ∪ B) w - charge S A w +
      ∑ i ∈ B \ A, if i ∈ S then z-w else 0 := by
  have hn (i : α) (hi : i ∈ B \ A) : 0 ≤ if i ∈ S then z-w else 0 := by
    split <;> linarith
  have h0 := Finset.sum_nonneg hn
  have h1 : charge S A w ≤ charge S (A ∪ B) w := by
    unfold charge
    split
    · next h => rw [ite_eq_left (h.trans Finset.subset_union_left)]
    · split <;> linarith
  by_cases hb : S ⊆ B
  · by_cases ha : S ⊆ A
    · have he : S ⊆ A ∩ B := fun i hi => Finset.mem_inter.mpr ⟨ha hi,hb hi⟩
      rw [show charge S B z = z from ite_eq_left hb, show charge S (A ∩ B) z = z from ite_eq_left he]
      linarith
    · obtain ⟨i,hi,hnA⟩ := Finset.not_subset.mp ha
      have hin : i ∈ B \ A := Finset.mem_sdiff.mpr ⟨hb hi,hnA⟩
      have h2 := Finset.single_le_sum hn hin
      rw [ite_eq_left hi] at h2
      unfold charge
      rw [ite_eq_left hb,ite_eq_right (fun h => ha (h.trans Finset.inter_subset_left)),
        ite_eq_left (hb.trans Finset.subset_union_right),ite_eq_right ha]
      linarith
  · have hn' : 0 ≤ charge S (A ∩ B) z := by unfold charge; split <;> linarith
    rw [show charge S B z = 0 from ite_eq_right hb]
    linarith

theorem level_nested {α β : Type*} [DecidableEq α] [Fintype β] (S : β → Finset α)
    (l : α → ℝ) (w z : β → ℝ) (s t : ℝ) (A B : Finset α) (hst : s < t)
    (hw : ∀ v, 0 ≤ w v) (hz : ∀ v, w v ≤ z v)
    (path : ∀ i, (∑ v, if i ∈ S v then z v-w v else 0) ≤ t-s)
    (ha : ∀ U, levelCost S l w s A ≤ levelCost S l w s U)
    (hb : ∀ U, levelCost S l z t B ≤ levelCost S l z t U) : B ⊆ A := by
  by_contra h
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp h
  have ne : (B \ A).Nonempty := ⟨i,Finset.mem_sdiff.mpr ⟨hi,hi'⟩⟩
  have less := Finset.sum_lt_sum_of_nonempty (f := fun i => 2*s-l i)
    (g := fun i => (2*t-l i) - ∑ v, if i ∈ S v then z v-w v else 0)
    ne (fun i _ => by linarith [path i])
  have h1 := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => charge_bound (S v) A B (w v) (z v) (hw v) (hz v))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_comm (s := Finset.univ) (t := B \ A)] at h1
  conv_rhs at less => rw [Finset.sum_sub_distrib]
  specialize ha (A ∪ B)
  specialize hb (A ∩ B)
  unfold levelCost at ha hb
  have hs := Finset.sum_sdiff (f := fun i => 2*s-l i) (Finset.subset_union_left (s₂ := B) (s₁ := A))
  have ht := Finset.sum_sdiff (f := fun i => 2*t-l i) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  have he : (A ∪ B) \ A = B \ A := by ext v; simp
  have hf : B \ (A ∩ B) = B \ A := by ext v; simp
  rw [he] at hs
  rw [hf] at ht
  linarith

theorem ramp_integral (a x H : ℝ) (hx : 0 ≤ x) (hxH : x ≤ H) :
    IntervalIntegrable (ramp a x) MeasureTheory.volume 0 H ∧
    (∫ t in (0:ℝ)..H, ramp a x t) = (x-a)^2-a^2 := by
  unfold ramp
  constructor
  · rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (show IntervalIntegrable (fun t : ℝ => 2*(t-a))
      MeasureTheory.volume 0 H from (by fun_prop : Continuous _).intervalIntegrable _ _)).indicator
        (show MeasurableSet {t | t ≤ x} from measurableSet_Iic)
  · rw [intervalIntegral.integral_indicator (show x ∈ Set.Icc (0:ℝ) H from ⟨hx,hxH⟩),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun u : ℝ => u) (g := fun _ => a)
      (continuous_id.intervalIntegrable _ _) (intervalIntegrable_const),integral_id,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring

theorem hinge_integral (a x H : ℝ) (ha : 0 ≤ a) (haH : a ≤ H) (hxH : x ≤ H) :
    IntervalIntegrable (hinge a x) MeasureTheory.volume 0 H ∧
    (∫ t in (0:ℝ)..H, hinge a x t) = max (x-a) 0 ^ 2 := by
  obtain ⟨h1,h2⟩ := ramp_integral a (max a x) H (ha.trans (le_max_left _ _)) (max_le haH hxH)
  obtain ⟨h3,h4⟩ := ramp_integral a a H ha haH
  refine ⟨h1.sub h3, ?_⟩
  unfold hinge
  rw [intervalIntegral.integral_sub h1 h3, h2, h4]
  rcases le_total a x with h|h
  · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring

theorem hinge_cut (a x t : ℝ) :
    hinge a x t = if t ≤ x then 2*max (t-a) 0 else 0 := by
  simp only [hinge,ramp,Set.indicator,Set.mem_ofPred_eq,max_def]
  split_ifs <;> linarith

theorem loss_integral {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (S : β → Finset α) (l p : α → ℝ) (a b m : β → ℝ) (H : ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ H)
    (hw : ∀ v, 0 ≤ a v ∧ a v ≤ b v ∧ b v ≤ H ∧ m v ≤ H)
    (hm : ∀ v t, S v ⊆ late p t ↔ t ≤ m v) :
    IntervalIntegrable (fun t => 2 * levelCost S l (fun v => spanCost (a v) (b v) t)
        t (late p t)) MeasureTheory.volume 0 H ∧
    (∫ t in (0:ℝ)..H, 2 * levelCost S l (fun v => spanCost (a v) (b v) t) t (late p t)) =
      correctedLoss l p a b m - ∑ i, l i ^ 2 := by
  let leaf (i : α) (t : ℝ) := ramp (l i) (p i) t + ramp 0 (p i) t
  let node (v : β) (t : ℝ) := hinge (a v) (m v) t - hinge (b v) (m v) t
  have hc : (fun t => 2 * levelCost S l (fun v => spanCost (a v) (b v) t) t (late p t)) =
      fun t => (∑ i, leaf i t) - ∑ v, node v t := by
    ext t
    unfold levelCost
    rw [mul_sub,show (∑ i ∈ late p t, (2*t-l i)) =
      ∑ i, if t ≤ p i then 2*t-l i else 0 from Finset.sum_filter _ _,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [leaf,ramp,Set.indicator,Set.mem_ofPred_eq]
      split <;> ring
    · apply Finset.sum_congr rfl
      intro v _
      simp only [node,hinge_cut,charge,hm,spanCost]
      split <;> ring
  have hl (i : α) : IntervalIntegrable (leaf i) MeasureTheory.volume 0 H ∧
      (∫ t in (0:ℝ)..H, leaf i t) = (p i-l i)^2+(p i)^2-l i^2 := by
    obtain ⟨h1,h2⟩ := ramp_integral (l i) (p i) H (hp i).1 (hp i).2
    obtain ⟨h3,h4⟩ := ramp_integral 0 (p i) H (hp i).1 (hp i).2
    refine ⟨h1.add h3,?_⟩
    unfold leaf
    rw [intervalIntegral.integral_add h1 h3,h2,h4]
    ring
  have hn (v : β) : IntervalIntegrable (node v) MeasureTheory.volume 0 H ∧
      (∫ t in (0:ℝ)..H, node v t) = max (m v-a v) 0 ^ 2 - max (m v-b v) 0 ^ 2 := by
    obtain ⟨h0,h,hb,hm'⟩ := hw v
    obtain ⟨h1,h2⟩ := hinge_integral (a v) (m v) H h0 (h.trans hb) hm'
    obtain ⟨h3,h4⟩ := hinge_integral (b v) (m v) H (h0.trans h) hb hm'
    refine ⟨h1.sub h3,?_⟩
    unfold node
    rw [intervalIntegral.integral_sub h1 h3,h2,h4]
  have hi : IntervalIntegrable (fun t => ∑ i, leaf i t) MeasureTheory.volume 0 H := by
    rw [show (fun t => ∑ i, leaf i t) = ∑ i, leaf i by ext; simp]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => (hl i).1)
  have hj : IntervalIntegrable (fun t => ∑ v, node v t) MeasureTheory.volume 0 H := by
    rw [show (fun t => ∑ i, node i t) = ∑ i, node i by ext; simp]
    exact IntervalIntegrable.sum Finset.univ (fun v _ => (hn v).1)
  rw [hc]
  refine ⟨hi.sub hj,?_⟩
  rw [intervalIntegral.integral_sub hi hj,
    intervalIntegral.integral_finsetSum (fun i _ => (hl i).1),
    intervalIntegral.integral_finsetSum (fun v _ => (hn v).1)]
  simp_rw [fun i => (hl i).2,fun v => (hn v).2]
  unfold correctedLoss
  rw [Finset.sum_sub_distrib]
  ring

theorem schedule_optimal {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (S : β → Finset α) (l p q : α → ℝ) (a b m r : β → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ H) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ H)
    (hw : ∀ v, 0 ≤ a v ∧ a v ≤ b v ∧ b v ≤ H ∧ m v ≤ H ∧ r v ≤ H)
    (hm : ∀ v t, S v ⊆ late p t ↔ t ≤ m v) (hr : ∀ v t, S v ⊆ late q t ↔ t ≤ r v)
    (hcut : ∀ t ∈ Set.Icc (0:ℝ) H, ∀ U,
      levelCost S l (fun v => spanCost (a v) (b v) t) t (late p t) ≤
        levelCost S l (fun v => spanCost (a v) (b v) t) t U) :
    correctedLoss l p a b m ≤ correctedLoss l q a b r := by
  obtain ⟨hi,he⟩ := loss_integral S l p a b m H hp
    (fun v => by obtain ⟨x,y,z,u,_⟩ := hw v; exact ⟨x,y,z,u⟩) hm
  obtain ⟨hj,hf⟩ := loss_integral S l q a b r H hq
    (fun v => by obtain ⟨x,y,z,_,u⟩ := hw v; exact ⟨x,y,z,u⟩) hr
  have h := intervalIntegral.integral_mono_on hH hi hj
    (fun t ht => mul_le_mul_of_nonneg_left (hcut t ht (late q t)) (by norm_num))
  rw [he,hf] at h
  linarith

open Filter Topology

theorem cut_schedule {α : Type*} [Fintype α] [DecidableEq α]
    (C : ℝ → Finset α → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hc : ∀ U, Continuous (fun t => C t U))
    (hz : ∀ U, C 0 Finset.univ ≤ C 0 U)
    (hn : ∀ s t, 0 ≤ s → s < t → t ≤ H → ∀ A B,
      (∀ U, C s A ≤ C s U) → (∀ U, C t B ≤ C t U) → B ⊆ A) :
    ∃ p : α → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ H) ∧
      ∀ t ∈ Set.Icc (0:ℝ) H, ∀ U, C t (late p t) ≤ C t U := by
  have ex (t : ℝ) : ∃ A, ∀ U, C t A ≤ C t U := by
    obtain ⟨A,_,h⟩ := Finset.exists_min_image Finset.univ (C t) Finset.univ_nonempty
    exact ⟨A,fun U => h U (Finset.mem_univ _)⟩
  choose A opt using ex
  let times (i : α) : Set ℝ := insert 0 {t | t ∈ Set.Icc (0:ℝ) H ∧ i ∈ A t}
  let p (i : α) := sSup (times i)
  have h0 (i : α) : 0 ∈ times i := Set.mem_insert _ _
  have hu (i : α) : H ∈ upperBounds (times i) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|h
    · exact hH
    · exact h.1.2
  have bounds (i : α) : 0 ≤ p i ∧ p i ≤ H :=
    ⟨le_csSup ⟨H,hu i⟩ (h0 i),csSup_le ⟨0,h0 i⟩ (hu i)⟩
  refine ⟨p,bounds,?_⟩
  intro t ht U
  rcases ht.1.eq_or_lt with he|hpos
  · subst t
    have hz' : late p 0 = Finset.univ := by
      ext i
      simp [late,(bounds i).1]
    rw [hz']
    exact hz U
  have he : ∀ᶠ s in 𝓝[<] t, ∀ i, i ∈ A s ↔ i ∈ late p t := by
    rw [eventually_all]
    intro i
    simp only [late,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hi : t ≤ p i
    · filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
      obtain ⟨u,hu',hsu⟩ := exists_lt_of_lt_csSup (s := times i) ⟨0,h0 i⟩ (hs.2.trans_le hi)
      rcases Set.mem_insert_iff.mp hu' with rfl|hu'
      · exact False.elim ((not_lt_of_ge hs.1.le) hsu)
      · exact iff_of_true (hn s u hs.1.le hsu hu'.1.2 _ _ (opt s) (opt u) hu'.2) hi
    · filter_upwards [Ioo_mem_nhdsLT hpos,Ioo_mem_nhdsLT (lt_of_not_ge hi)] with s hs hs'
      have hn' : i ∉ A s := by
        intro hmem
        have hs0 : s ∈ times i := Set.mem_insert_iff.mpr
          (Or.inr ⟨⟨hs.1.le,hs.2.le.trans ht.2⟩,hmem⟩)
        exact (not_lt_of_ge (le_csSup ⟨H,hu i⟩ hs0)) hs'.1
      exact iff_of_false hn' hi
  apply le_of_tendsto_of_tendsto (b := 𝓝[<] t)
    (hc (late p t)).continuousWithinAt (hc U).continuousWithinAt
  filter_upwards [he] with s hs
  rw [← Finset.ext hs]
  exact opt s U

theorem joint_minimum {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (S : β → Finset α) (l : α → ℝ) (a b : β → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hne : ∀ v, (S v).Nonempty) (hl : ∀ i, 0 ≤ l i)
    (hw : ∀ v, 0 ≤ a v ∧ a v ≤ b v ∧ b v ≤ H)
    (path : ∀ i t, 0 ≤ t → t ≤ H →
      (∑ v, if i ∈ S v then spanCost (a v) (b v) t else 0) = t) :
    ∃ p : α → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ H) ∧
      ∀ q : α → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ H) →
        correctedLoss l p a b (fun v => (S v).inf' (hne v) p) ≤
        correctedLoss l q a b (fun v => (S v).inf' (hne v) q) := by
  let w := fun (t : ℝ) (v : β) => spanCost (a v) (b v) t
  let C := fun t => levelCost S l (w t) t
  have hc (U : Finset α) : Continuous (fun t => C t U) := by
    unfold C levelCost
    apply Continuous.sub
    · exact continuous_finsetSum U (fun i _ => by fun_prop)
    · refine continuous_finsetSum Finset.univ (fun v _ => ?_)
      unfold charge w spanCost
      split <;> fun_prop
  have hz (U : Finset α) : C 0 Finset.univ ≤ C 0 U := by
    have hw0 (v : β) : w 0 v = 0 := by
      unfold w spanCost
      obtain ⟨h1,h2,_⟩ := hw v
      rw [max_eq_right (by linarith : 0-a v ≤ 0),max_eq_right (by linarith : 0-b v ≤ 0),sub_self]
    unfold C levelCost
    simp only [hw0,charge,ite_self,Finset.sum_const_zero,sub_zero]
    exact Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ U)
      (fun i _ _ => by linarith [hl i])
  have hn (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ H) (A B : Finset α)
      (ha : ∀ U, C s A ≤ C s U) (hb : ∀ U, C t B ≤ C t U) : B ⊆ A := by
    refine level_nested S l (w s) (w t) s t A B hst
      (fun v => (span_nonnegative _ _ s t (hw v).2.1 hst.le).1)
      (fun v => (span_nonnegative _ _ s t (hw v).2.1 hst.le).2) ?_ ha hb
    intro i
    have hp : (∑ v, if i ∈ S v then w t v - w s v else 0) =
        (∑ v, if i ∈ S v then w t v else 0) - ∑ v, if i ∈ S v then w s v else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      split <;> simp
    rw [hp,show (∑ v, if i ∈ S v then w t v else 0) = t from path i t (hs.trans hst.le) ht,
      show (∑ v, if i ∈ S v then w s v else 0) = s from path i s hs (hst.le.trans ht)]
  obtain ⟨p,hp,hcut⟩ := cut_schedule C H hH hc hz hn
  refine ⟨p,hp,?_⟩
  intro q hq
  have hm (r : α → ℝ) (v : β) (t : ℝ) :
      S v ⊆ late r t ↔ t ≤ (S v).inf' (hne v) r := by
    simp only [Finset.le_inf'_iff,Finset.subset_iff,late,Finset.mem_filter,Finset.mem_univ,true_and]
  refine schedule_optimal S l p q a b _ _ H hH hp hq ?_ (hm p) (hm q) hcut
  intro v
  obtain ⟨i,hi⟩ := hne v
  exact ⟨(hw v).1,(hw v).2.1,(hw v).2.2,
    (Finset.inf'_le p hi).trans (hp i).2,(Finset.inf'_le q hi).trans (hq i).2⟩

end DatedProjection
