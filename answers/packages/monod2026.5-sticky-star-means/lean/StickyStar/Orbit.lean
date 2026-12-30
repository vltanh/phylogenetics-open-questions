module

public import StickyStar.Construction

@[expose] public section

/-! Actual relabeling orbits of arbitrary ultrametrics, with no prescribed
topology or complete-root-outgroup assumption. -/
namespace StickyStar

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

omit [Fintype X] [DecidableEq X] [Nontrivial X] in
theorem frame_active (t : Frame X) : Active (t 0) (t 1) (t 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hh := t.injective h <;> norm_num at hh

private def frameOfActive (r a b : X) (h : Active r a b) : Frame X :=
  ⟨![r,a,b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Active]⟩

private abbrev ActiveTriple (X : Type*) :=
  {p : X × X × X // Active p.1 p.2.1 p.2.2}

private def frameTripleEquiv : Frame X ≃ ActiveTriple X where
  toFun t := ⟨(t 0,t 1,t 2), frame_active t⟩
  invFun t := frameOfActive t.1.1 t.1.2.1 t.1.2.2 t.2
  left_inv t := by
    ext i
    fin_cases i <;> rfl
  right_inv t := by
    apply Subtype.ext
    rfl

omit [DecidableEq X] [Nontrivial X] in
theorem frame_card : Fintype.card (Frame X) =
    Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) := by
  simp [Frame, Nat.descFactorial_succ, mul_comm, mul_assoc]

omit [DecidableEq X] [Nontrivial X] in
theorem sum_frames_eq_tripleSum (f : X → X → X → ℝ) :
    (∑ t : Frame X, f (t 0) (t 1) (t 2)) = tripleSum f := by
  classical
  let g : X × X × X → ℝ := fun p => f p.1 p.2.1 p.2.2
  calc
    (∑ t : Frame X, f (t 0) (t 1) (t 2)) =
        ∑ t : ActiveTriple X, g t.1 :=
      Fintype.sum_equiv frameTripleEquiv _ _ (fun _ => rfl)
    _ = ∑ p ∈ (Finset.univ : Finset (X × X × X)).filter
          (fun p => Active p.1 p.2.1 p.2.2), g p := by
      exact (Finset.sum_subtype _ (by intro p; simp) g).symm
    _ = ∑ p : X × X × X, if Active p.1 p.2.1 p.2.2 then g p else 0 := by
      rw [Finset.sum_filter]
    _ = tripleSum f := by
      simp only [Fintype.sum_prod_type, tripleSum, g]

private def frameActionEquiv (σ : Equiv.Perm X) : Frame X ≃ Frame X where
  toFun := frameAction σ
  invFun := frameAction σ.symm
  left_inv t := by ext i; simp [frameAction]
  right_inv t := by ext i; simp [frameAction]

omit [DecidableEq X] [Nontrivial X] in
theorem frame_action_sum (σ : Equiv.Perm X) (f : Frame X → ℝ) :
    (∑ t, f (frameAction σ t)) = ∑ t, f t :=
  (frameActionEquiv σ).sum_comp f

omit [Fintype X] [DecidableEq X] [Nontrivial X] in
/-- The label action is transitive on ordered triples of distinct taxa. -/
theorem frame_action_transitive (s t : Frame X) :
    ∃ σ : Equiv.Perm X, frameAction σ s = t := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair s t s.injective t.injective
  exact ⟨σ, by ext i; exact hσ i⟩

omit [Nontrivial X] in
theorem frame_orbit_sum_eq (f : Frame X → ℝ) (s t : Frame X) :
    (∑ σ : Equiv.Perm X, f (frameAction σ s)) =
      ∑ σ : Equiv.Perm X, f (frameAction σ t) := by
  obtain ⟨τ, hτ⟩ := frame_action_transitive s t
  calc
    (∑ σ : Equiv.Perm X, f (frameAction σ s)) =
        ∑ σ : Equiv.Perm X, f (frameAction (σ * τ) s) :=
      (Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f (frameAction σ s))).symm
    _ = ∑ σ : Equiv.Perm X, f (frameAction σ t) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [← hτ]
      rfl

omit [Nontrivial X] in
/-- Double counting ordered triples in a permutation orbit. -/
theorem frame_orbit_count (f : Frame X → ℝ) (t₀ : Frame X) :
    (Fintype.card (Frame X) : ℝ) *
        (∑ σ : Equiv.Perm X, f (frameAction σ t₀)) =
      (Fintype.card (Equiv.Perm X) : ℝ) * (∑ t : Frame X, f t) := by
  calc
    _ = ∑ t : Frame X, ∑ σ : Equiv.Perm X, f (frameAction σ t) := by
      simp_rw [← frame_orbit_sum_eq f t₀]
      simp
    _ = ∑ σ : Equiv.Perm X, ∑ t : Frame X, f (frameAction σ t) := Finset.sum_comm
    _ = _ := by simp_rw [frame_action_sum]; simp

theorem triOsc_exact (x y z : ℝ) :
    triOsc x y z = (z-min x y) + (x-min y z) + (y-min z x) := by
  simp only [triOsc, max_def, min_def]
  split_ifs <;> linarith

omit [Fintype X] [DecidableEq X] [Nontrivial X] in
theorem local_support_cyclic (v : Array X) (hs : Symmetric v) (r a b : X) :
    triOsc (v r a) (v r b) (v a b) =
      localSupport v r a b + localSupport v b r a + localSupport v a b r := by
  rw [triOsc_exact]
  simp only [localSupport]
  rw [hs b r, hs a r, hs b a]

omit [DecidableEq X] [Nontrivial X] in
theorem local_support_sum (v : Array X) (hs : Symmetric v) :
    3 * tripleSum (localSupport v) = triangleSum v := by
  have h₁ := tripleSum_rotate (localSupport v)
  have h₂ := tripleSum_rotate (fun r a b => localSupport v b r a)
  have h₃ : triangleSum v = tripleSum (fun r a b =>
      localSupport v r a b + localSupport v b r a + localSupport v a b r) := by
    apply tripleSum_congr
    intro r a b _
    exact local_support_cyclic v hs r a b
  rw [tripleSum_add, tripleSum_add] at h₃
  linarith

omit [Nontrivial X] in
theorem frame_orbit_support [Nonempty (Frame X)] (v : Array X) (hs : Symmetric v)
    (t₀ : Frame X) :
    (∑ σ : Equiv.Perm X,
        localSupport v ((frameAction σ t₀) 0) ((frameAction σ t₀) 1)
          ((frameAction σ t₀) 2)) / (Fintype.card (Equiv.Perm X) : ℝ) =
      triangleSum v / (3 * (Fintype.card (Frame X) : ℝ)) := by
  let f : Frame X → ℝ := fun t => localSupport v (t 0) (t 1) (t 2)
  have hcount := frame_orbit_count f t₀
  have hlocal := local_support_sum v hs
  rw [← sum_frames_eq_tripleSum] at hlocal
  have hP : (Fintype.card (Equiv.Perm X) : ℝ) ≠ 0 := by positivity
  have hT : (3 * (Fintype.card (Frame X) : ℝ)) ≠ 0 := by positivity
  apply (div_eq_div_iff hP hT).mpr
  have hlocal' := congrArg (fun z : ℝ => (Fintype.card (Equiv.Perm X) : ℝ) * z) hlocal
  dsimp [f] at hcount
  nlinarith

/-- An ultrametric has a globally maximal pair incident to every taxon. -/
theorem ultrametric_max_neighbor (u : Array X) (hu : Ultrametric u) (a : X) :
    ∃ r, a ≠ r ∧ u a r = fmax (fun e : Edge X => u e.1.1 e.1.2) := by
  obtain ⟨e, he⟩ := fmax_attained (fun e : Edge X => u e.1.1 e.1.2)
  let c := e.1.1
  let d := e.1.2
  have hcd : c ≠ d := e.2
  by_cases hac : a = c
  · subst a
    exact ⟨d, hcd, he.symm⟩
  by_cases had : a = d
  · subst a
    exact ⟨c, Ne.symm hcd, (hu.1 d c).trans he.symm⟩
  have hc := le_fmax (fun e : Edge X => u e.1.1 e.1.2) ⟨(c,a),Ne.symm hac⟩
  have hd := le_fmax (fun e : Edge X => u e.1.1 e.1.2) ⟨(d,a),Ne.symm had⟩
  have ht := hu.2 c d a hcd (Ne.symm hac) (Ne.symm had)
  change u c a ≤ _ at hc
  change u d a ≤ _ at hd
  have he' : fmax (fun e : Edge X => u e.1.1 e.1.2) = u c d := he
  by_cases hca : u c a = fmax (fun e : Edge X => u e.1.1 e.1.2)
  · exact ⟨c, hac, (hu.1 a c).trans hca⟩
  · refine ⟨d, had, ?_⟩
    rw [hu.1 a d]
    rw [max_def] at ht
    split_ifs at ht with hle
    · exact le_antisymm hd (by linarith)
    · exfalso
      apply hca
      exact le_antisymm hc (by linarith)

/-- Every nonstar ultrametric has an actual global-minimum cherry pair and
two global-maximum cross pairs on one ordered distinct triple. -/
theorem ultrametric_extreme_frame (u : Array X) (hu : Ultrametric u)
    (hR : 0 < oscillation u) :
    ∃ t : Frame X,
      u (t 1) (t 2) = fmin (fun e : Edge X => u e.1.1 e.1.2) ∧
      u (t 0) (t 1) = fmax (fun e : Edge X => u e.1.1 e.1.2) ∧
      u (t 0) (t 2) = fmax (fun e : Edge X => u e.1.1 e.1.2) := by
  obtain ⟨e, he⟩ := fmin_attained (fun e : Edge X => u e.1.1 e.1.2)
  let a := e.1.1
  let b := e.1.2
  have hab : a ≠ b := e.2
  obtain ⟨r, har, hra⟩ := ultrametric_max_neighbor u hu a
  have he' : fmin (fun e : Edge X => u e.1.1 e.1.2) = u a b := he
  have hrb : r ≠ b := by
    intro h
    subst r
    unfold oscillation at hR
    linarith
  have hactive : Active r a b := ⟨Ne.symm har, hrb, hab⟩
  have hupp := le_fmax (fun e : Edge X => u e.1.1 e.1.2) ⟨(r,b),hrb⟩
  have htri := hu.2 r a b (Ne.symm har) hrb hab
  rw [hu.1 r a, hra] at htri
  have hroot : u r b = fmax (fun e : Edge X => u e.1.1 e.1.2) := by
    change u r b ≤ _ at hupp
    unfold oscillation at hR
    rw [max_def] at htri
    split_ifs at htri <;> linarith
  refine ⟨frameOfActive r a b hactive, ?_, ?_, ?_⟩
  · exact he.symm
  · exact (hu.1 r a).trans hra
  · exact hroot

theorem extreme_frame_distance (u v : Array X) (t : Frame X)
    (hlo : u (t 1) (t 2) = fmin (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₁ : u (t 0) (t 1) = fmax (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₂ : u (t 0) (t 2) = fmax (fun e : Edge X => u e.1.1 e.1.2)) :
    oscillation u + localSupport v (t 0) (t 1) (t 2) ≤ distance v u := by
  have h := frame_active t
  have h₁ := difference_le_oscillation (fun a b => v a b-u a b) h.2.2 h.1
  have h₂ := difference_le_oscillation (fun a b => v a b-u a b) h.2.2 h.2.1
  rw [hlo,hhi₁] at h₁
  rw [hlo,hhi₂] at h₂
  change _ ≤ distance v u at h₁ h₂
  unfold oscillation localSupport
  rw [min_def]
  split_ifs <;> linarith

/-- The same actual extremal pair inequalities survive every relabeling. -/
theorem relabeled_extreme_square (u v : Array X) (t : Frame X)
    (hlo : u (t 1) (t 2) = fmin (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₁ : u (t 0) (t 1) = fmax (fun e : Edge X => u e.1.1 e.1.2))
    (hhi₂ : u (t 0) (t 2) = fmax (fun e : Edge X => u e.1.1 e.1.2))
    (σ : Equiv.Perm X) :
    (oscillation u)^2 + 2 * oscillation u *
      localSupport v ((frameAction σ t) 0) ((frameAction σ t) 1)
        ((frameAction σ t) 2) ≤ (distance v (relabel σ u))^2 := by
  have h := frame_active (frameAction σ t)
  have h₁ := difference_le_oscillation (fun a b => v a b-relabel σ u a b) h.2.2 h.1
  have h₂ := difference_le_oscillation (fun a b => v a b-relabel σ u a b) h.2.2 h.2.1
  simp only [relabel, frameAction, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at h₁ h₂
  rw [hlo,hhi₁] at h₁
  rw [hlo,hhi₂] at h₂
  have hbound : oscillation u +
      localSupport v ((frameAction σ t) 0) ((frameAction σ t) 1)
        ((frameAction σ t) 2) ≤ distance v (relabel σ u) := by
    change _ ≤ distance v (relabel σ u) at h₁ h₂
    unfold oscillation localSupport
    simp only [frameAction, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rw [min_def]
    split_ifs <;> linarith
  exact square_support _ _ _ (oscillation_nonneg _) (oscillation_nonneg u) hbound

/-- Any nonstar ultrametric, averaged over its actual label-permutation
orbit, has a uniform global linear gap at the star. -/
theorem orbit_gap [Nonempty (Frame X)] (u v : Array X)
    (hu : Ultrametric u) (hv : Symmetric v) :
    (oscillation u)^2 + oscillation u /
      (3 * (Fintype.card (Frame X) : ℝ)) * oscillation v ≤ orbitObjective u v := by
  classical
  have hR := oscillation_nonneg u
  have hP : 0 < (Fintype.card (Equiv.Perm X) : ℝ) := by positivity
  have hT : 0 < (Fintype.card (Frame X) : ℝ) := by positivity
  by_cases hz : oscillation u = 0
  · rw [hz]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul, zero_add]
    exact div_nonneg (Finset.sum_nonneg (fun σ _ => sq_nonneg _)) hP.le
  · have hp : 0 < oscillation u := lt_of_le_of_ne hR (Ne.symm hz)
    obtain ⟨t, hlo, hhi₁, hhi₂⟩ := ultrametric_extreme_frame u hu hp
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm X)))
      (fun σ _ => relabeled_extreme_square u v t hlo hhi₁ hhi₂ σ)
    let L := ∑ σ : Equiv.Perm X,
      localSupport v ((frameAction σ t) 0) ((frameAction σ t) 1)
        ((frameAction σ t) 2)
    have hsum' : (Fintype.card (Equiv.Perm X) : ℝ) * (oscillation u)^2 +
        2 * oscillation u * L ≤
        ∑ σ : Equiv.Perm X, (distance v (relabel σ u))^2 := by
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum, L] using hsum
    have havg := frame_orbit_support v hv t
    change L / (Fintype.card (Equiv.Perm X) : ℝ) =
      triangleSum v / (3 * (Fintype.card (Frame X) : ℝ)) at havg
    have htri := oscillation_le_triangles v hv
    have hgap : oscillation u /
        (3 * (Fintype.card (Frame X) : ℝ)) * oscillation v ≤
        2 * oscillation u * (L / (Fintype.card (Equiv.Perm X) : ℝ)) := by
      rw [havg]
      have hm := mul_le_mul_of_nonneg_left htri
        (div_nonneg hR (show (0 : ℝ) ≤ 3 * Fintype.card (Frame X) by positivity))
      convert hm using 1; ring
    unfold orbitObjective
    apply (le_div_iff₀ hP).mpr
    have hm := mul_le_mul_of_nonneg_right hgap hP.le
    have hcancel : (L / (Fintype.card (Equiv.Perm X) : ℝ)) *
        (Fintype.card (Equiv.Perm X) : ℝ) = L := div_mul_cancel₀ L (ne_of_gt hP)
    have hm' : (oscillation u / (3 * (Fintype.card (Frame X) : ℝ)) * oscillation v) *
        (Fintype.card (Equiv.Perm X) : ℝ) ≤ 2 * oscillation u * L := by
      calc
        _ ≤ (2 * oscillation u * (L / (Fintype.card (Equiv.Perm X) : ℝ))) *
            (Fintype.card (Equiv.Perm X) : ℝ) := hm
        _ = 2 * oscillation u *
            ((L / (Fintype.card (Equiv.Perm X) : ℝ)) *
              (Fintype.card (Equiv.Perm X) : ℝ)) := by ring
        _ = _ := by rw [hcancel]
    nlinarith

end StickyStar
