module

public import LogDetAnomalies.ZoneDefs
public import LogDetAnomalies.Complement

@[expose] public section

namespace LogDetAnomalies
open Finset Filter Topology

private theorem point_sum {X I : Type*} [TopologicalSpace X] {u : X}
    (d : Finset I) {f : X → I → ℝ} (hf : ∀ i ∈ d, ContinuousAt (fun x => f x i) u) :
    ContinuousAt (fun x => ∑ i ∈ d, f x i) u :=
  tendsto_finsetSum (f:=fun i x => f x i) d hf

private theorem point_prod {X I : Type*} [TopologicalSpace X] {u : X}
    (d : Finset I) {f : X → I → ℝ} (hf : ∀ i ∈ d, ContinuousAt (fun x => f x i) u) :
    ContinuousAt (fun x => ∏ i ∈ d, f x i) u :=
  tendsto_finsetProd (f:=fun i x => f x i) d hf

theorem path_continuous {E : Type*} [DecidableEq E] (a b : E → ℝ) (s O : ℝ)
    (hs : 0 < s) (V : Finset E) (L : List E) (k : E → ℝ) (hk : ∀ e, 0 < k e) :
    ContinuousAt (fun u => pathValue a b u s O V L) k := by
  induction L with
  | nil => simp only [pathValue]; exact continuousAt_const
  | cons e es ih =>
    by_cases he : e ∈ V
    · simp only [pathValue,he,↓reduceIte,stage,survival]
      have pos : k e + s ≠ 0 := ne_of_gt (add_pos (hk e) hs)
      have cv : ContinuousAt (fun u : E → ℝ => u e) k := (continuous_apply e).continuousAt
      have cs := cv.add (continuousAt_const (y:=s))
      have ce : ContinuousAt (fun u : E → ℝ => early s (u e) (a e) (b e)) k := by
        have ct : ContinuousAt (fun u : E → ℝ => Real.exp (-s * a e) * (u e / (u e + s)) *
            (1 - Real.exp (-(u e + s) * (b e - a e)))) k :=
          (continuousAt_const.mul (cv.div cs pos)).mul
            (continuousAt_const.sub (cs.neg.mul continuousAt_const).rexp)
        apply ct.congr
        have ev : ∀ᶠ u : E → ℝ in 𝓝 k, 0 < u e :=
          (isOpen_lt continuous_const (continuous_apply e)).eventually_mem (hk e)
        exact ev.mono (fun u hu => (early_closed (a:=a e) (b:=b e)
          (ne_of_gt (add_pos hu hs))).symm)
      exact ce.add ((cv.neg.mul continuousAt_const).rexp.mul ih)
    · simpa only [pathValue,he,↓reduceIte] using ih

theorem score_continuous {E H J M : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (a b : E → ℝ) (s : J → ℝ) (R z : ℝ) (α : H → ℝ)
    (A : (H → Bool) → List E) (V : (H → Bool) → Finset E)
    (hs : ∀ j, 0 < s j) (u : Parameters H E) (hk : ∀ e, 0 < u.2 e) :
    ContinuousAt (detScore terms c a b s R z α A V) u := by
  unfold detScore
  apply point_sum
  intro m _
  apply ContinuousAt.mul continuousAt_const
  apply point_prod
  intro j _
  unfold meanValue
  apply point_sum
  intro x _
  apply ContinuousAt.mul
  · apply Continuous.continuousAt
    unfold switchProb
    apply continuous_finsetProd
    intro h _
    unfold localLaw profile
    split_ifs <;> fun_prop
  · exact (path_continuous a b (s j) _ (hs j) _ _ u.2 hk).comp continuous_snd.continuousAt

theorem zone_open {E H : Type*} [Fintype H] [Fintype E]
    (f g : Parameters H E → ℝ)
    (cf : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt f u)
    (cg : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt g u) :
    IsOpen {u | u ∈ domain H E ∧ f u < g u} := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨⟨hp,hk⟩,lt⟩
  have pe : ∀ᶠ y : Parameters H E in 𝓝 u, ∀ h, y.1 h ∈ Set.Ioo (0:ℝ) 1 :=
    eventually_all.mpr (fun h =>
      (isOpen_Ioo.preimage ((continuous_apply h).comp continuous_fst)).eventually_mem (hp h))
  have ke : ∀ᶠ y : Parameters H E in 𝓝 u, ∀ e, 0 < y.2 e :=
    eventually_all.mpr (fun e =>
      (isOpen_lt continuous_const ((continuous_apply e).comp continuous_snd)).eventually_mem (hk e))
  exact (pe.and ke).and ((cf _ hk).eventually_lt (cg _ hk) lt)

theorem supported_zone {E H : Type*} [Fintype E] [Fintype H]
    (f g : Parameters H E → ℝ)
    (cf : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt f u)
    (cg : ∀ u, (∀ e, 0 < u.2 e) → ContinuousAt g u)
    (μ : MeasureTheory.Measure (Parameters H E))
    (full : ∀ U : Set (Parameters H E), IsOpen U → U.Nonempty → U ⊆ domain H E → 0 < μ U) :
    (∃ u ∈ domain H E, f u < g u) ↔ 0 < μ {u | u ∈ domain H E ∧ f u < g u} := by
  constructor
  · intro h
    exact full _ (zone_open f g cf cg) h (fun _ hu => hu.1)
  · intro h
    by_contra h'
    have z : {u | u ∈ domain H E ∧ f u < g u} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun u hu => h' ⟨u,hu⟩
    simp [z] at h

theorem positive_anomaly_iff {E H J M : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    [Fintype E] [Fintype J] [Nonempty J] [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (hn : ∀ m, 0 ≤ c m) (active : ∃ m, 0 < c m ∧ (terms m).Nonempty)
    (a b : E → ℝ) (s : J → ℝ) (R z : ℝ) (hs : ∀ j, 0 < s j) (hz : 0 < z)
    (he : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ R)
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (hl : ∀ t, chronological a b R 0 (A t)) (nd : ∀ t, (A t).Nodup)
    (table : routeTable A C)
    (μ : MeasureTheory.Measure (Parameters H E))
    (full : ∀ U : Set (Parameters H E), IsOpen U → U.Nonempty → U ⊆ domain H E → 0 < μ U) :
    witness α A B C ↔ 0 < μ {u | u ∈ domain H E ∧
      detScore terms c a b s R z α A B u < detScore terms c a b s R z α A C u} := by
  rw [← supported_zone _ _ (score_continuous _ _ _ _ _ _ _ _ _ _ hs)
    (score_continuous _ _ _ _ _ _ _ _ _ _ hs) μ full]
  refine Iff.trans (mixture_structure_iff terms c hn active a b s R z hs hz he α ha A B C hl nd table) ?_
  constructor
  · rintro ⟨p,k,hp,hk,h⟩
    exact ⟨(p,k),⟨hp,hk⟩,h⟩
  · rintro ⟨⟨p,k⟩,⟨hp,hk⟩,h⟩
    exact ⟨p,k,hp,hk,h⟩

theorem interior_strict {E H : Type*} [Fintype E] [Fintype H]
    (f g : Parameters H E → ℝ) (p : H → ℝ) (k : E → ℝ)
    (hp : ∀ h, p h ∈ Set.Icc (0:ℝ) 1) (hk : ∀ e, 0 < k e)
    (cf : ContinuousAt f (p,k)) (cg : ContinuousAt g (p,k)) (lt : f (p,k) < g (p,k)) :
    ∃ u ∈ domain H E, f u < g u := by
  let d (t : ℝ) := ((fun h => (1-t) * p h + t/2),k)
  have cd : Continuous d := by unfold d; fun_prop
  have zero : d 0 = (p,k) := by simp [d]
  have nb : ∀ᶠ t in 𝓝[>] (0:ℝ), f (d t) < g (d t) := by
    have hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 (p,k)) := by
      rw [← zero]
      exact cd.continuousAt.continuousWithinAt
    exact hd.eventually (cf.eventually_lt cg lt)
  have iv : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,hbt,ht,ht'⟩ := (nb.and iv).exists
  refine ⟨d t,⟨?_,hk⟩,hbt⟩
  intro h
  dsimp only [d]
  have hh := mul_nonneg (sub_nonneg.mpr ht'.le) (hp h).1
  have hh' := mul_le_mul_of_nonneg_left (hp h).2 (sub_nonneg.mpr ht'.le)
  constructor <;> linarith

theorem positive_reverse {E H J M : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    [Fintype E] [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (hn : ∀ m, 0 ≤ c m) (active : ∃ m, 0 < c m ∧ (terms m).Nonempty)
    (a b : E → ℝ) (s : J → ℝ) (R z : ℝ) (hs : ∀ j, 0 < s j) (hz : 0 < z)
    (α : H → ℝ)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (t : H → Bool) (hl : chronological a b R 0 (A t))
    (sub : ∀ e ∈ A t, e ∈ C t → e ∈ B t) (extra : ∃ e ∈ A t, e ∈ B t ∧ e ∉ C t)
    (μ : MeasureTheory.Measure (Parameters H E))
    (full : ∀ U : Set (Parameters H E), IsOpen U → U.Nonempty → U ⊆ domain H E → 0 < μ U) :
    0 < μ {u | u ∈ domain H E ∧
      detScore terms c a b s R z α A C u < detScore terms c a b s R z α A B u} := by
  let p : H → ℝ := fun h => if t h then 1 else 0
  let k : E → ℝ := fun _ => 1
  have hp (h) : p h ∈ Set.Icc (0:ℝ) 1 := by unfold p; split <;> simp
  have hk (e) : 0 < k e := one_pos
  have ct (V) := score_continuous terms c a b s R z α A V hs
  refine (supported_zone _ _ (ct C) (ct B) μ full).mp
    (interior_strict _ _ p k hp hk (ct C _ hk) (ct B _ hk) ?_)
  let O (j : J) := rootTransform (s j) z R
  let v (V : (H → Bool) → Finset E) (j : J) := pathValue a b k (s j) (O j) (V t) (A t)
  simp only [detScore,p,corner_mean]
  apply (minor_comparison terms c hn active (v C) (v B) ?_).2.2
  · intro j
    obtain ⟨pos,up⟩ := root_bounds (age:=R) (hs j) hz
    exact strict_path a b k _ _ R (hs j) hk pos up.le 0 le_rfl _ _ _ hl sub extra
  · intro j
    obtain ⟨pos,up⟩ := root_bounds (age:=R) (hs j) hz
    exact pos.trans_le (path_bounds a b k _ _ R (hs j) hk pos up.le 0 le_rfl (C t) _ hl).1

end LogDetAnomalies
