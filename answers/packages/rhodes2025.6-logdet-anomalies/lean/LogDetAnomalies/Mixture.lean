module

public import LogDetAnomalies.Slice

@[expose] public section

namespace LogDetAnomalies
open Finset

theorem coordinate_order {E I : Type*} [DecidableEq E] [Fintype I]
    (a b k : E → ℝ) (s O R : ℝ) (hs : 0 < s) (hk : ∀ e, 0 < k e)
    (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (w : I → ℝ) (hw : Distribution w)
    (A : I → List E) (B C : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i))
    (sub : ∀ i, 0 < w i → ∀ e ∈ A i, e ∈ C i → e ∈ B i) :
    meanValue a b k s O w A C ≤ meanValue a b k s O w A B := by
  have ord := mean_order a b k s O R hs hk hO hR w hw A B C hl sub
  have hb := mean_positive a b k s O R hs hk hO hR w hw A B hl
  have hc := mean_positive a b k s O R hs hk hO hR w hw A C hl
  rw [jc_logdet _ hb, jc_logdet _ hc, ← not_lt, jc_order_iff hb hc, not_lt] at ord
  exact ord

theorem joint_rates {E I J : Type*} [DecidableEq E] [Fintype I] [Fintype J] [Nonempty J]
    (a b : E → ℝ) (e : E) (s O : J → ℝ) (R : ℝ) (hs : ∀ j, 0 < s j)
    (ha : 0 ≤ a e) (hab : a e < b e) (hbr : b e ≤ R)
    (hO : ∀ j, 0 < O j) (hR : ∀ j, O j ≤ Real.exp (-s j * R))
    (w : I → ℝ) (hw : Distribution w) (A : I → List E) (B C : I → Finset E)
    (hl : ∀ i, chronological a b R 0 (A i)) (hn : ∀ i, (A i).Nodup)
    (gap : hitMass w A B e < hitMass w A C e) :
    ∃ k : E → ℝ, (∀ f, 0 < k f) ∧ ∀ j,
      meanValue a b k (s j) (O j) w A B < meanValue a b k (s j) (O j) w A C := by
  have hR0 : 0 < R := (ha.trans_lt hab).trans_le hbr
  let G (j : J) := (hitMass w A C e - hitMass w A B e) *
    (stage (s j) 1 (a e) (b e) (O j) - O j)
  have pos (j : J) : 0 < G j := by
    have hdec := Real.exp_le_exp.mpr (show -s j*R ≤ -s j*b e by nlinarith [hs j])
    exact mul_pos (sub_pos.mpr gap) (sub_pos.mpr
      (stage_bounds (hs j) (by norm_num : (0:ℝ)<1) ha hab (hO j).le ((hR j).trans hdec)).1)
  obtain ⟨j0,_,least⟩ := exists_min_image univ G univ_nonempty
  let l := G j0 / (2*R)
  have hl0 : 0 < l := div_pos (pos j0) (by positivity)
  have hmul : l*(2*R) = G j0 := div_mul_cancel₀ _ (by positivity)
  refine ⟨boost e 1 l,fun f => by unfold boost; split <;> positivity,?_⟩
  intro j
  have h1 := (mean_estimate a b e (s j) (O j) R 1 l (hs j) (by norm_num) hl0
    (hO j) (hR j) w hw A B hl hn).2
  have h2 := (mean_estimate a b e (s j) (O j) R 1 l (hs j) (by norm_num) hl0
    (hO j) (hR j) w hw A C hl hn).1
  have hlt : l * R < G j := lt_of_lt_of_le (by linarith [mul_pos hl0 hR0]) (least j (mem_univ _))
  unfold G at hlt
  linarith

theorem minor_comparison {J M : Type*} [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (hn : ∀ m, 0 ≤ c m) (active : ∃ m, 0 < c m ∧ (terms m).Nonempty)
    (X Y : J → ℝ) (pos : ∀ j, 0 < X j) :
    let F (V : J → ℝ) := ∑ m, c m * ∏ j ∈ terms m, V j
    0 < F X ∧ ((∀ j, X j ≤ Y j) → F X ≤ F Y) ∧ ((∀ j, X j < Y j) → F X < F Y) := by
  intro F
  obtain ⟨i,hi,ht⟩ := active
  have each (le : ∀ j, X j ≤ Y j) (m : M) :
      c m * ∏ j ∈ terms m, X j ≤ c m * ∏ j ∈ terms m, Y j :=
    mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => (pos j).le) (fun j _ => le j)) (hn m)
  refine ⟨?_,fun le => sum_le_sum (fun m _ => each le m),?_⟩
  · apply sum_pos'
    · exact fun m _ => mul_nonneg (hn m) (prod_nonneg (fun j _ => (pos j).le))
    · exact ⟨i,mem_univ _,mul_pos hi (prod_pos (fun j _ => pos j))⟩
  · intro lt
    apply sum_lt_sum (fun m _ => each (fun j => (lt j).le) m)
    exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left
      (prod_lt_prod_of_nonempty₀ (fun j _ => pos j) (fun j _ => lt j) ht) hi⟩

theorem mixture_structure_iff {E H J M : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    [Fintype J] [Nonempty J] [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (hn : ∀ m, 0 ≤ c m) (active : ∃ m, 0 < c m ∧ (terms m).Nonempty)
    (a b : E → ℝ) (s : J → ℝ) (R z : ℝ) (hs : ∀ j, 0 < s j) (hz : 0 < z)
    (he : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ R)
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (hl : ∀ t, chronological a b R 0 (A t)) (nd : ∀ t, (A t).Nodup)
    (table : routeTable A C) :
    let F (p : H → ℝ) (k : E → ℝ) (V : (H → Bool) → Finset E) :=
      ∑ m, c m * ∏ j ∈ terms m, meanValue a b k (s j) (rootTransform (s j) z R)
          (switchProb p α) (A ∘ firstSwitch) (V ∘ secondSwitch)
    witness α A B C ↔ ∃ (p : H → ℝ) (k : E → ℝ),
      (∀ h, p h ∈ Set.Ioo (0:ℝ) 1) ∧ (∀ e, 0 < k e) ∧ F p k B < F p k C := by
  intro F
  let O (j : J) := rootTransform (s j) z R
  have hO (j) : 0 < O j := (root_bounds (age:=R) (hs j) hz).1
  have hR (j) : O j ≤ Real.exp (-s j * R) := (root_bounds (hs j) hz).2.le
  have hw (p : H → ℝ) (hp : ∀ h, p h ∈ Set.Ioo (0:ℝ) 1) : Distribution (switchProb p α) :=
    switch_distribution p α (fun h => Set.Ioo_subset_Icc_self (hp h)) ha
  let val (p : H → ℝ) (k : E → ℝ) (V : (H → Bool) → Finset E) (j : J) :=
    meanValue a b k (s j) (O j) (switchProb p α) (A ∘ firstSwitch) (V ∘ secondSwitch)
  have vp (p k V) (hp : ∀ h, p h ∈ Set.Ioo (0:ℝ) 1) (hk : ∀ e, 0 < k e)
      (j : J) : 0 < val p k V j :=
    mean_positive a b k _ _ R (hs j) hk (hO j) (hR j) _ (hw p hp)
      (A ∘ firstSwitch) (V ∘ secondSwitch) (fun _ => hl _)
  constructor
  · intro wit
    obtain ⟨e,p,hp,gap⟩ := interior_gap α ha A B C (route_splice α A C table) wit
    obtain ⟨ha',hab,hbr⟩ := he e
    obtain ⟨k,hk,rev⟩ := joint_rates a b e s O R hs ha' hab hbr hO hR _
      (hw p hp) _ _ _ (fun _ => hl _) (fun _ => nd _) gap
    exact ⟨p,k,hp,hk,(minor_comparison terms c hn active (val p k B) (val p k C)
      (vp p k B hp hk)).2.2 rev⟩
  · rintro ⟨p,k,hp,hk,rev⟩
    by_contra bad
    refine (not_le.mpr rev) ((minor_comparison terms c hn active (val p k C) (val p k B)
      (vp p k C hp hk)).2.1 ?_)
    intro j
    refine coordinate_order a b k _ _ R (hs j) hk (hO j) (hR j) _ (hw p hp)
      (A ∘ firstSwitch) (B ∘ secondSwitch) (C ∘ secondSwitch) (fun _ => hl _) ?_
    intro x pos e hx hc
    by_contra he'
    exact bad ⟨x,switch_allowed p α x pos,e,hx,hc,he'⟩

end LogDetAnomalies
