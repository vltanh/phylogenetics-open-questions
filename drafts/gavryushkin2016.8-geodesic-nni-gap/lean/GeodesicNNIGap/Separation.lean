import GeodesicNNIGap.Crossings

/-!
Actual edge-endpoint clade separation, its affine preservation, and active
path isolation. These supply the delicate different-hierarchy-group step
of the common-support extension without postulating a tree-space metric.
-/

noncomputable section

namespace GeodesicNNIGap

def EdgeInternal {V I : Type*} (edge : I → V × V) (C : Set V) (e : I) : Prop :=
  (edge e).1 ∈ C ∧ (edge e).2 ∈ C

def EdgeBoundary {V I : Type*} (edge : I → V × V) (C : Set V) (e : I) : Prop :=
  ((edge e).1 ∈ C ∧ (edge e).2 ∉ C) ∨
    ((edge e).1 ∉ C ∧ (edge e).2 ∈ C)

def SeparatedClade {V I : Type*} (edge : I → V × V) (C : Set V) (h : I → ℝ) : Prop :=
  ∀ e f, EdgeInternal edge C e → EdgeBoundary edge C f → h e < h f

/-- A separated internal edge cannot collide with a boundary edge. -/
theorem internal_boundary_ne {V I : Type*} (edge : I → V × V)
    (C : Set V) (h : I → ℝ) (hsep : SeparatedClade edge C h)
    (e f : I) (he : EdgeInternal edge C e) (hf : EdgeBoundary edge C f) :
    h e ≠ h f :=
  ne_of_lt (hsep e f he hf)

theorem affine_strict_order (a b c d s : ℝ) (hac : a < c) (hbd : b < d)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : affine a b s < affine c d s := by
  have h := no_crossing_same_sign (a-c) (b-d) s (sub_neg.mpr hac) (sub_neg.mpr hbd) hs hs'
  unfold affine at h ⊢
  nlinarith

/-- A common endpoint clade remains separated from every boundary edge. -/
theorem separated_clade_affine {V I : Type*} (edge : I → V × V) (C : Set V)
    (a b : I → ℝ) (ha : SeparatedClade edge C a) (hb : SeparatedClade edge C b)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    SeparatedClade edge C (fun e => affine (a e) (b e) s) := by
  intro e f he hf
  exact affine_strict_order _ _ _ _ s (ha e f he hf) (hb e f he hf) hs hs'

def ActiveStep {V I : Type*} (edge : I → V × V) (h : I → ℝ)
    (t : ℝ) (x y : V) : Prop :=
  ∃ f, h f < t ∧ (edge f = (x,y) ∨ edge f = (y,x))

/-- At the height of an internal edge no active step can cross its clade boundary. -/
theorem active_step_preserves_clade {V I : Type*} (edge : I → V × V)
    (C : Set V) (h : I → ℝ) (hsep : SeparatedClade edge C h)
    (e : I) (he : EdgeInternal edge C e) (t : ℝ) (het : h e = t)
    {x y : V} (hstep : ActiveStep edge h t x y) : x ∈ C ↔ y ∈ C := by
  classical
  obtain ⟨f,hft,hxy⟩ := hstep
  have hnot : ¬ EdgeBoundary edge C f := by
    intro hf
    have hlt := hsep e f he hf
    rw [het] at hlt
    exact (not_lt_of_gt hlt) hft
  have hiff : (edge f).1 ∈ C ↔ (edge f).2 ∈ C := by
    constructor
    · intro hx
      by_contra hy
      exact hnot (Or.inl ⟨hx,hy⟩)
    · intro hy
      by_contra hx
      exact hnot (Or.inr ⟨hx,hy⟩)
  rcases hxy with hxy | hyx
  · simpa only [hxy, Prod.fst, Prod.snd] using hiff
  · simpa only [hyx, Prod.fst, Prod.snd] using hiff.symm

/-- Hence active forest components incident to internal and outside edges
cannot coincide across a preserved common-clade boundary. -/
theorem active_reach_preserves_clade {V I : Type*} (edge : I → V × V)
    (C : Set V) (h : I → ℝ) (hsep : SeparatedClade edge C h)
    (e : I) (he : EdgeInternal edge C e) (t : ℝ) (het : h e = t)
    {x y : V} (hpath : Relation.ReflTransGen (ActiveStep edge h t) x y) :
    x ∈ C ↔ y ∈ C := by
  induction hpath with
  | refl => exact Iff.rfl
  | tail _ hstep ih =>
      exact ih.trans (active_step_preserves_clade edge C h hsep e he t het hstep)

end GeodesicNNIGap
