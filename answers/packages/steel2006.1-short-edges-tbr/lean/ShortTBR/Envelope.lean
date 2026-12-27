module
public import ShortTBR.Corners
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

def Covered (P : Pt → Prop) (a : Pt) :=
  ∀ f, Blend f → ∃ b, P b ∧ f b ≤ f a

def interior (y : ℝ) (a : Pt) := Triangle y a.1 a.2

variable {y p : ℝ} {a b : Pt} {P Q R : Pt → Prop}

theorem Covered.use {P : Pt → Prop} (a : Pt) (h : P a) : Covered P a :=
  fun _ _ => ⟨a,h,le_rfl⟩

theorem Covered.apply₂ (ca : Covered P a) (cb : Covered Q b)
    (op : Pt → Pt → Pt)
    (l : ∀ u v c w, op (mix w u v) c = mix w (op u c) (op v c))
    (r : ∀ u v c w, op c (mix w u v) = mix w (op c u) (op c v))
    (test : ∀ u v, P u → Q v → Covered R (op u v)) : Covered R (op a b) := by
  intro f hf
  obtain ⟨u,pu,hu⟩ := ca (fun u => f (op u b)) (by
    intro w i j
    dsimp only
    rw [l,hf])
  obtain ⟨v,qv,hv⟩ := cb (fun v => f (op u v)) (by
    intro w i j
    dsimp only
    rw [r,hf])
  obtain ⟨z,hz,gz⟩ := test u v pu qv f hf
  exact ⟨z,hz,gz.trans (hv.trans hu)⟩

theorem Covered.map (ca : Covered P a) (op : Pt → Pt)
    (l : ∀ u v w, op (mix w u v) = mix w (op u) (op v))
    (test : ∀ u, P u → Covered R (op u)) : Covered R (op a) := by
  intro f hf
  obtain ⟨u,pu,hu⟩ := ca (fun u => f (op u)) (by intro w i j;dsimp only;rw [l,hf])
  obtain ⟨z,hz,gz⟩ := test u pu f hf
  exact ⟨z,hz,gz.trans hu⟩

theorem msg_covered (hy : 0 < y) (ht : interior y a) : Covered (vertex y) a := by
  intro f hf
  obtain ⟨u,v,w,hu,hv,hw,eq,i,j⟩ := barycentric hy ht
  by_contra! bad
  have x := bad (base y,fixed y) (Or.inl rfl)
  have z := bad (base y,base y*corr y) (Or.inr (Or.inl rfl))
  have t := bad (1,corr y) (Or.inr (Or.inr rfl))
  have m : u*f (base y,fixed y)+v*f (base y,base y*corr y)+w*f (1,corr y) = f a := by
    rw [blend_form hf (base y,fixed y),blend_form hf (base y,base y*corr y),
      blend_form hf (1,corr y),blend_form hf a]
    dsimp only
    linear_combination f (0,0) * eq + (f (1,0)-f (0,0))*i + (f (0,1)-f (0,0))*j
  linarith only [mul_le_mul_of_nonneg_left x.le hu,mul_le_mul_of_nonneg_left z.le hv,
    mul_lt_mul_of_pos_left t hw,congrArg (· * f a) eq,m]

theorem fringe_covered (hy : 0 < y) (he : 1-2*p = corr y)
    {t : Fringe} (ht : within p p t) : Covered (vertex y) (msg t) :=
  msg_covered hy (triangle hy he ht)

theorem attach_mix' (a b c : Pt) (w : ℝ) :
    attach c (mix w a b) = mix w (attach c a) (attach c b) := by
  ext <;> simp [attach,mix,mixR] <;> ring

theorem tag_mix' (a b c : Pt) (w : ℝ) :
    tag c (mix w a b) = mix w (tag c a) (tag c b) := by
  ext <;> simp [tag,mix,mixR] <;> ring

theorem covered_attach (ca : Covered (vertex y) a) (cb : Covered (vertex y) b) :
    Covered (oldCorner y) (attach a b) :=
  ca.apply₂ cb attach attach_mix attach_mix' fun u v pu qv =>
    Covered.use _ ⟨u,v,pu,qv,rfl⟩

theorem old_covered (hy : 0 < y) (he : 1-2*p = corr y)
    {r : Route} (v : r.valid p p) (m : r.branching) :
    Covered (oldCorner y) (traceOf r).old := by
  cases r with
  | tip => exact False.elim m
  | pair t u =>
    exact covered_attach (fringe_covered hy he v.1) (fringe_covered hy he v.2)
  | step t q r =>
    have z := fringe_covered hy he (original_valid v.2.2.2.2 v.2.1 v.2.2.1)
    rw [original_msg] at z
    exact covered_attach (fringe_covered hy he v.1) z

end ShortTBR
