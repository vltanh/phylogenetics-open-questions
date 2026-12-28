module
public import ParametricIntersections.Counts
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ParametricIntersections
open Finset
open scoped Classical


lemma min_root {s : Set Form} (hs : s.Finite) (hex : ∃ f ∈ s, 0 < f.b) :
    ∃ f ∈ s, 0 < f.b ∧ ∀ g ∈ s, 0 < g.b → f.root ≤ g.root := by
  let t := {f ∈ s | 0 < f.b}
  obtain ⟨v,hv,p⟩ := hex
  obtain ⟨f,hf,h⟩ := Set.exists_min_image t Form.root (hs.sep _) ⟨v,hv,p⟩
  exact ⟨f,hf.1,hf.2,fun g hg b => h g ⟨hg,b⟩⟩

lemma root_le (f : Form) (hb : 0 < f.b) (x : ℚ) : f.eval x ≤ 0 ↔ x ≤ f.root := by
  unfold Form.eval Form.root
  rw [sub_nonpos,le_div_iff₀ (by exact_mod_cast hb : (0:ℚ) < f.b),mul_comm]

theorem ray_identity (p : ScaledPoint) (u : Direction) (f ref : Counts) (x : ℚ)
    (hp : 0 < p.denom) :
    (Form.mk ((p.denom:ℤ)*((ref.«matches»:ℤ)-f.«matches») - f.gradientDiff ref p.numer)
      ((p.denom:ℤ) * f.gradientDiff ref u)).eval x =
    p.denom * (f.score (advance p.point u x) - ref.score (advance p.point u x)) := by
  unfold Form.eval Counts.score advance Counts.gradientDiff ScaledPoint.point
  push_cast
  field_simp
  ring

lemma intercept {s : Set Counts} {p : ScaledPoint} {ref : Counts} {u : Direction}
    (h : Optimal s ref p.point) (hp : 0 < p.denom) {g : Form}
    (hg : g ∈ rayForms s ref p u) : 0 ≤ g.a := by
  obtain ⟨f,hf,rfl⟩ := hg
  have hs := ray_identity p u f ref 0 hp
  have same : advance p.point u 0 = p.point := by simp [advance]
  rw [same] at hs
  have t := hs.le.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.mpr (h.2 _ hf)))
  simp only [Form.eval,mul_zero,zero_sub,neg_nonpos] at t
  exact_mod_cast t

theorem ray_endpoint {α : Type*} (a b : List α) (ref : Counts) (p : ScaledPoint)
    (u : Direction) (hopt : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom)
    (hex : ∃ f ∈ rayForms (localCounts a b) ref p u, 0 < f.b) :
    ∃ f ∈ rayForms (localCounts a b) ref p u,
      0 < f.b ∧ RayEnd (rayForms (localCounts a b) ref p u) f.root := by
  obtain ⟨f,hf,hb,h⟩ := min_root ((local_finite a b).image _) hex
  have pos := intercept hopt hp hf
  refine ⟨f,hf,hb,div_nonneg (by exact_mod_cast pos) (by exact_mod_cast hb.le),?_⟩
  intro x hx
  refine ⟨fun H => (root_le f hb x).mp (H f hf),?_⟩
  intro he g hg
  rcases lt_or_ge 0 g.b with b|b
  · exact (root_le g b x).mpr (he.trans (h g hg b))
  · exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast b) hx).trans
      (by exact_mod_cast intercept hopt hp hg))

theorem ray_without_competitor {α : Type*} (a b : List α) (ref : Counts)
    (p : ScaledPoint) (u : Direction) (hopt : Optimal (localCounts a b) ref p.point)
    (hp : 0 < p.denom)
    (hno : ∀ f ∈ rayForms (localCounts a b) ref p u, f.b ≤ 0) :
    ∀ x : ℚ, 0 ≤ x → ∀ f ∈ rayForms (localCounts a b) ref p u, f.eval x ≤ 0 := by
  intro x hx g hg
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hno _ hg) hx).trans
    (by exact_mod_cast intercept hopt hp hg))

theorem angle_endpoint {α : Type*} (a b : List α) (ref : Counts) (p : Point)
    (d w : Direction) (hchart : AngleChart (localCounts a b) ref p d w) :
    ∃ f ∈ angleForms (localCounts a b) ref p d w,
      0 < f.b ∧ AngleEnd (angleForms (localCounts a b) ref p d w) f.root := by
  obtain ⟨_,_,_,hd,hw,g,hg,neg⟩ := hchart
  have hex : ∃ f ∈ angleForms (localCounts a b) ref p d w, 0 < f.b :=
    ⟨_,⟨g,hg,rfl⟩,neg_pos.mpr neg⟩
  have ht : (tight (localCounts a b) ref p).Finite := (local_finite a b).sep _
  obtain ⟨f,hf,hb,h⟩ := min_root (ht.image _) hex
  refine ⟨f,hf,hb,fun x => ⟨fun H => (root_le f hb x).mp (H f hf),?_⟩⟩
  intro he l hl
  rcases lt_or_ge 0 l.b with b|b
  · exact (root_le l b x).mpr (he.trans (h l hl b))
  · obtain ⟨m,hm,rfl⟩ := hl
    have hz := le_antisymm (hd m hm) (neg_nonpos.mp b)
    simpa [Form.eval,hz] using hw m hm hz

end ParametricIntersections
