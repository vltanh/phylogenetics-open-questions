module
public import RobustPlacement.Defs
public section
namespace RobustPlacement

theorem crossing_range {x y : ℝ} (hx : 0 ≤ x) : 0 ≤ crossing x y ∧ crossing x y ≤ 1 := by
  unfold crossing
  split_ifs with h
  · have hp : 0 < x-y := by linarith
    exact ⟨div_nonneg hx hp.le,(div_le_one hp).mpr (by linarith)⟩
  · norm_num

theorem crossing_lt {x y : ℝ} (hx : 0 ≤ x) (hy : y < 0) : crossing x y < 1 := by
  simp only [crossing,hy,if_true]
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem before_crossing {x y t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : t ≤ crossing x y) :
    0 ≤ blend x y t := by
  unfold crossing at h
  unfold blend
  split_ifs at h with hy
  · have bound := (le_div_iff₀ (show 0 < x-y by linarith)).1 h
    nlinarith
  · exact add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg ht (by linarith))

theorem at_crossing {x y : ℝ} (hx : 0 ≤ x) (h : crossing x y < 1) :
    blend x y (crossing x y) = 0 := by
  unfold crossing at h ⊢
  split_ifs at * with hy
  · unfold blend
    field_simp [show x-y ≠ 0 by linarith]
    ring
  · linarith

theorem exit_face (a b : ℝ) (p u : Point) (hp : feasible a b p) (hu : ¬ feasible a b u) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ feasible a b (segment p u t) ∧ onFace a b (segment p u t) := by
  obtain ⟨pl,pr,ph⟩ := hp
  let L := crossing (p.1-a) (u.1-a)
  let R := crossing (b-p.1) (b-u.1)
  let H := crossing p.2 u.2
  let t := min L (min R H)
  have l := crossing_range (y := u.1-a) (sub_nonneg.mpr pl)
  have r := crossing_range (y := b-u.1) (sub_nonneg.mpr pr)
  have h := crossing_range (y := u.2) ph
  have ltL : t ≤ L := min_le_left ..
  have ltR : t ≤ R := (min_le_right ..).trans (min_le_left ..)
  have ltH : t ≤ H := (min_le_right ..).trans (min_le_right ..)
  have nonneg : 0 ≤ t := le_min l.1 (le_min r.1 h.1)
  have strict : t < 1 := by
    by_contra! hi
    apply hu
    by_cases hl : a ≤ u.1
    · by_cases hr : u.1 ≤ b
      · refine ⟨hl,hr,?_⟩
        by_contra! hn
        exact (not_lt_of_ge hi) (lt_of_le_of_lt ltH (crossing_lt ph hn))
      · exact False.elim ((not_lt_of_ge hi) (lt_of_le_of_lt ltR (crossing_lt (sub_nonneg.mpr pr) (by linarith))))
    · exact False.elim ((not_lt_of_ge hi) (lt_of_le_of_lt ltL (crossing_lt (sub_nonneg.mpr pl) (by linarith))))
  have linL : blend p.1 u.1 t-a = blend (p.1-a) (u.1-a) t := by unfold blend; ring
  have linR : b-blend p.1 u.1 t = blend (b-p.1) (b-u.1) t := by unfold blend; ring
  refine ⟨t,nonneg,strict.le,?_,?_⟩
  · change a ≤ blend p.1 u.1 t ∧ blend p.1 u.1 t ≤ b ∧ 0 ≤ blend p.2 u.2 t
    have hL := before_crossing (sub_nonneg.mpr pl) nonneg ltL
    have hR := before_crossing (sub_nonneg.mpr pr) nonneg ltR
    exact ⟨by linarith,by linarith,before_crossing ph nonneg ltH⟩
  · change blend p.1 u.1 t=a ∨ blend p.1 u.1 t=b ∨ blend p.2 u.2 t=0
    rcases min_cases L (min R H) with ⟨e,_⟩ | ⟨e,_⟩
    · have eq : t=L := e
      have hs : L < 1 := eq ▸ strict
      have zero := at_crossing (sub_nonneg.mpr pl) hs
      change blend (p.1-a) (u.1-a) L=0 at zero
      rw [← eq] at zero; left; linarith
    · rcases min_cases R H with ⟨e2,_⟩ | ⟨e2,_⟩
      · have eq : t=R := e.trans e2
        have hs : R<1 := eq ▸ strict
        have zero := at_crossing (sub_nonneg.mpr pr) hs
        change blend (b-p.1) (b-u.1) R=0 at zero
        rw [← eq] at zero; right; left; linarith
      · have eq : t=H := e.trans e2
        have hs : H < 1 := eq ▸ strict
        rw [eq]; exact Or.inr (Or.inr (at_crossing ph hs))

/-- Result 2. A feasible unconstrained minimizer or a point on one of three
faces is at least as good as any proposed placement. -/
theorem three_faces (a b : ℝ) (F : Point → ℝ) (conv : convexCost F)
    (u : Point) (best : ∀ p, F u ≤ F p) (p : Point) (hp : feasible a b p) :
    (feasible a b u ∧ F u ≤ F p) ∨
    ∃ z, feasible a b z ∧ onFace a b z ∧ F z ≤ F p := by
  by_cases hu : feasible a b u
  · exact Or.inl ⟨hu,best p⟩
  · obtain ⟨t,ht,ht',v,f⟩ := exit_face a b p u hp hu
    refine Or.inr ⟨_,v,f,(conv p u t ht ht').trans ?_⟩
    nlinarith [mul_nonneg ht (sub_nonneg.mpr (best p))]

end RobustPlacement
