import GeodesicNNIGap.Crossings

/-! Clade isolation on supporting trees and coordinate flags. -/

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

open Submodule

def coords {I V : Type*} [AddCommGroup V] [Module ℝ V] (u : I → V) (S : Set I) :=
  span ℝ (u '' S)

theorem prefix_shear {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module ℝ V]
    (u : I → V) (S : Set I) (i j : I) (hne : i ≠ j)
    (hpre : j ∈ S → i ∈ S) (c : ℝ) :
    coords (Function.update u j (u j + c • u i)) S = coords u S := by
  let v := Function.update u j (u j + c • u i)
  have hi : v i = u i := Function.update_of_ne hne _ _
  have hj : v j = u j + c • u i := Function.update_self _ _ _
  have mem (w : I → V) (k : I) (hk : k ∈ S) : w k ∈ coords w S :=
    subset_span (Set.mem_image_of_mem w hk)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    change v k ∈ coords u S
    by_cases h : k = j
    · subst k
      rw [hj]
      exact add_mem (mem _ _ hk) (smul_mem _ _ (mem _ _ (hpre hk)))
    rw [show v k = u k from Function.update_of_ne h _ _]
    exact mem _ _ hk
  · apply span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    change u k ∈ coords v S
    by_cases h : k = j
    · subst k
      rw [show u j = v j - c • v i by rw [hi,hj,add_sub_cancel_right]]
      exact sub_mem (mem _ _ hk) (smul_mem _ _ (mem _ _ (hpre hk)))
    rw [← show v k = u k from Function.update_of_ne h _ _]
    exact mem _ _ hk

theorem coords_inf {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (S T : Set I) :
    coords u S ⊓ coords u T = coords u (S ∩ T) := by
  ext x
  simp only [coords, Submodule.mem_inf, u.mem_span_image, Set.subset_inter_iff]

theorem coords_sup {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : I → V) (S T : Set I) :
    coords u S ⊔ coords u T = coords u (S ∪ T) := by
  rw [coords,coords,coords,Set.image_union,span_union]

theorem relative_rank_test {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (S T : Set I) (i : I) (hi : i ∉ S) :
    coords u (insert i S) ≤ coords u S ⊔ coords u T ↔ i ∈ T := by
  rw [coords_sup]
  constructor
  · intro h
    have hm : u i ∈ coords u (insert i S) := u.self_mem_span_image.mpr (Set.mem_insert _ _)
    exact (u.self_mem_span_image.mp (h hm)).resolve_left hi
  · intro ht
    exact span_mono (Set.image_mono (Set.insert_subset (Or.inr ht) Set.subset_union_left))

theorem forced_middle {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (S T : Set I) (i j : I) (hi : i ∉ T) (hj : j ∈ T) :
    coords u S ⊔ (coords u (insert i (insert j S)) ⊓ coords u T) =
      coords u (insert j S) := by
  rw [coords_inf,coords_sup]
  congr 1
  ext k
  simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_insert_iff]
  grind

theorem threshold_sandwich {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (a b : I → ℝ) (x y s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    coords u {i | a i ≤ x} ⊓ coords u {i | b i ≤ y} ≤
      coords u {i | affine (a i) (b i) s ≤ affine x y s} ∧
    coords u {i | affine (a i) (b i) s ≤ affine x y s} ≤
      coords u {i | a i ≤ x} ⊔ coords u {i | b i ≤ y} := by
  rw [coords_inf,coords_sup]
  constructor
  · apply span_mono
    apply Set.image_mono
    intro i h
    exact add_le_add (mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ht))
      (mul_le_mul_of_nonneg_left h.2 hs)
  · apply span_mono
    apply Set.image_mono
    intro i h
    by_cases hi : a i ≤ x
    · exact Or.inl hi
    exact Or.inr (le_of_not_gt (fun hj =>
      (affine_strict_order x y (a i) (b i) s (lt_of_not_ge hi) hj hs ht).not_ge h))

theorem simultaneous_prefix {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (L H T : Set I) (h : L ⊆ H) :
    coords u H ⊓ (coords u L ⊔ coords u T) = coords u (L ∪ (H ∩ T)) := by
  rw [coords_sup, coords_inf]
  congr 1
  ext i
  simp only [Set.mem_inter_iff, Set.mem_union]
  grind

theorem prefix_pair {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Module.Basis I ℝ V) (L H T : Set I) (h : L ⊆ H) (v : V) :
    v ∈ coords u (L ∪ (H ∩ T)) ↔ v ∈ coords u H ∧ v ∈ coords u L ⊔ coords u T := by
  rw [← simultaneous_prefix u L H T h]
  rfl

theorem block_coordinate {I : Type*} (a b : I → ℝ) (w s : ℝ) (hs : 0 < s) (ht : s < 1)
    (i j : I) (h₁ : affine (a i) (b i) s = w)
    (h₂ : affine (a j) (b j) s = w) (hij : a i < a j) : b j < b i := by
  unfold affine at *
  by_contra! h
  have hle := mul_le_mul_of_nonneg_left h hs.le
  have hlt := mul_lt_mul_of_pos_left hij (sub_pos.mpr ht)
  linarith

end GeodesicNNIGap
