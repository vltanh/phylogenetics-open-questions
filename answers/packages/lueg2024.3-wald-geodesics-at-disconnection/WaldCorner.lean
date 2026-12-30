import ThreeTaxa

noncomputable section
namespace WaldCorner
open Set

/-- Distances are divided by sqrt 2 to convert Frobenius norm into
off-diagonal Euclidean norm. The type isolates the two local distance
comparisons obtained from the ambient information metric. -/
structure LocalInformation (D : Tri → Tri → ℝ) : Prop where
  triangle : ∀ x y z, Valid x → Valid y → Valid z → D x z≤D x y+D y z
  symmetry : ∀ x y, Valid x → Valid y → D x y=D y x
  radial : ∀ x, Valid x → rad x≤1/100 → (19/20:ℝ)*rad x≤D x 0
  chord : ∀ x y, (∀ u∈Icc (0:ℝ) 1, Valid (blend x y u)) →
    (∀ u∈Icc (0:ℝ) 1, ∀ i, blend x y u i∈Icc 0 (1/100:ℝ)) →
    D x y≤(21/20:ℝ)*gap x y

theorem zero_valid : Valid 0 := by simp [Valid,Set.mem_Ico]
theorem centre_valid {x : Tri} (hx : Valid x) {r : ℝ} (hr : rad x=r) (small : r≤1/2) :
    Valid (centre r) := by
  have eq : blend x (centre r) 1=centre r := funext (fun i => by simp [blend])
  rw [←eq]
  exact centre_segment_valid hx hr small (u:=1) (by norm_num [Set.mem_Icc])

theorem short_leg {D : Tri → Tri → ℝ} (H : LocalInformation D)
    {x : Tri} (hx : Valid x) {r : ℝ} (hr : rad x=r) (small : r≤1/100) :
    D x (centre r)≤(7/8:ℝ)*r := by
  have e := H.chord x (centre r) (fun _ hu => centre_segment_valid hx hr (by linarith) hu)
    (fun _ hu i => have h := segment_box hx hr hu i; ⟨h.1,h.2.trans small⟩)
  have g := centre_gap (x:=x) (fun i => (hx.1 i).1)
  rw [hr] at g
  have pp : 0≤r := hr ▸ rad_nonneg _
  have bound : gap x (centre r) ≤ (5/6:ℝ)*r := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [_root_.sq_nonneg r]
  linarith

theorem bypass_apex {D : Tri → Tri → ℝ} (H : LocalInformation D)
    {x y : Tri} (hx : Valid x) (hy : Valid y) {r : ℝ} (hr : 0<r) (small : r≤1/100)
    (rx : rad x=r) (ry : rad y=r) : D x y < D x 0 + D 0 y := by
  have hc := centre_valid hx rx (by linarith)
  have tri := H.triangle x (centre r) y hx hc hy
  rw [H.symmetry (centre r) y hc hy] at tri
  have a := short_leg H hx rx small
  have b := short_leg H hy ry small
  have lo := H.radial x hx (rx ▸ small)
  have ro := H.radial y hy (ry ▸ small)
  rw [rx] at lo
  rw [ry] at ro
  rw [H.symmetry 0 y zero_valid hy]
  linarith

/-- Unit-speed minimization can equivalently be replaced by a positive speed
and increasing affine reparametrization on the given interval. -/
theorem no_interior_apex {D : Tri → Tri → ℝ} (H : LocalInformation D)
    {g : ℝ → Tri} {a t b : ℝ} (at' : a<t) (tb : t<b)
    (con : ContinuousOn g (Icc a b)) (valid : ∀s∈Icc a b, Valid (g s))
    (geod : ∀ s∈Icc a b, ∀ u∈Icc a b, s≤u → D (g s) (g u)=u-s) :
    g t≠0 := by
  intro zero
  have ab := at'.trans tb
  have va : a∈Icc a b := ⟨le_rfl,ab.le⟩
  have vb : b∈Icc a b := ⟨ab.le,le_rfl⟩
  have vt : t∈Icc a b := ⟨at'.le,tb.le⟩
  have dd : D 0 0=0 := by simpa [zero] using geod t vt t vt le_rfl
  have not0a : g a≠0 := by
    intro h
    have seg := geod a va t vt at'.le
    rw [h,zero,dd] at seg
    linarith
  have not0b : g b≠0 := by
    intro h
    have seg := geod t vt b vb tb.le
    rw [h,zero,dd] at seg
    linarith
  have pA := lt_of_le_of_ne (rad_nonneg (g a)) (Ne.symm (mt (rad_zero_iff _).mp not0a))
  have pB := lt_of_le_of_ne (rad_nonneg (g b)) (Ne.symm (mt (rad_zero_iff _).mp not0b))
  let r := min (1/100:ℝ) (min (rad (g a)) (rad (g b)))
  have pr : 0<r := lt_min (by norm_num) (lt_min pA pB)
  have small : r≤1/100 := min_le_left _ _
  have la : r≤rad (g a) := (min_le_right _ _).trans (min_le_left _ _)
  have lb : r≤rad (g b) := (min_le_right _ _).trans (min_le_right _ _)
  have mid : rad (g t)=0 := by simp [zero]
  let f (s : ℝ) := rad (g s)
  have fc : ContinuousOn f (Icc a b) := continuous_rad.comp_continuousOn con
  have ca : ContinuousOn f (Icc a t) := fc.mono (fun _ h => ⟨h.1,h.2.trans tb.le⟩)
  have cb : ContinuousOn f (Icc t b) := fc.mono (fun _ h => ⟨at'.le.trans h.1,h.2⟩)
  have low : f t≤r := by change rad (g t) ≤ r; rw [mid]; exact pr.le
  obtain ⟨s,hs,ers⟩ := intermediate_value_Icc' at'.le ca (show r∈Icc (f t) (f a) from ⟨low,la⟩)
  obtain ⟨u,hu,eru⟩ := intermediate_value_Icc tb.le cb (show r∈Icc (f t) (f b) from ⟨low,lb⟩)
  have ss : s∈Icc a b := ⟨hs.1,hs.2.trans tb.le⟩
  have uu : u∈Icc a b := ⟨at'.le.trans hu.1,hu.2⟩
  have shorter := bypass_apex H (valid s ss) (valid u uu) pr small ers eru
  rw [←zero,geod s ss u uu (hs.2.trans hu.1),geod s ss t vt hs.2,geod t vt u uu hu.1] at shorter
  linarith

end WaldCorner
