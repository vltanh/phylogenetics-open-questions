module
public import StemShift.Match
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StemShift
open Finset
open scoped Classical

variable {S T K V : Type}

theorem recurs (D : Finset ℝ) (s t : K → Set ℝ)
    (pos : ∀ d ∈ D, 0 ≤ d) (nn : ∀ k x, x ∈ s k → 0 ≤ x)
    (h : ∀ k, adds D (s k) (t k)) (d : ℝ) (hd : d ∈ D) :
    ∀ k, 0 ∈ t k → d ∈ t k := by
  intro k hk
  obtain ⟨a,ha,x,hx,e⟩ := (h k 0).mp hk
  have z : x = 0 := by linarith [pos a ha,nn k x hx]
  exact (h k d).mpr ⟨d,hd,x,hx,by rw [z,add_zero]⟩

theorem repetition (D : Finset ℝ) (s t : K → Set ℝ)
    (pos : ∀ d ∈ D, 0 ≤ d) (nn : ∀ k x, x ∈ s k → 0 ≤ x)
    (h : ∀ k, adds D (s k) (t k)) (d : ℝ) (hd : d ∈ D) (nz : 0 < d) :
    uniformShift t := by
  exact ⟨d,nz,recurs D s t pos nn h d hd⟩

theorem descent (B : Block K) (non : B.tgt.Nonempty)
    (zero : ∀ b ∈ B.tgt, ∀ d ∈ shifts B b, d = 0) :
    (∀ a ∈ B.src, B.send a = a) ∧ B.src = B.tgt ∧ B.left = B.right := by
  have eq (a : ℝ) (ha : a ∈ B.src) : B.send a = a := by
    have t := zero (B.send a) (B.lands a ha) (a-B.send a)
      (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,rfl⟩)
    exact (sub_eq_zero.mp t).symm
  refine ⟨eq,?_,?_⟩
  · ext a
    exact ⟨fun h => eq a h ▸ B.lands a h, fun h => (fixed B a h).1⟩
  obtain ⟨b,hb⟩ := non
  funext k
  ext x
  rw [B.transfer k b hb x]
  constructor
  · exact fun h => ⟨b,(fixed B b hb).1,(fixed B b hb).2,x,h,rfl⟩
  rintro ⟨a,ha,e,y,hy,t⟩
  have : x = y := by linarith [eq a ha]
  exact this.symm ▸ hy

theorem rigid (B : Block K) (non : B.tgt.Nonempty) (stop : ¬ uniformShift B.right) :
    (∀ a ∈ B.src, B.send a = a) ∧ B.src = B.tgt ∧ B.left = B.right := by
  apply descent B non
  intro b hb d hd
  obtain ⟨_,pos,h⟩ := rows B b hb
  exact le_antisymm (le_of_not_gt fun lt =>
    stop (repetition _ _ _ pos B.sign h d hd lt)) (pos d hd)

theorem test (D : Finset ℝ) (t : Set ℝ) :
    (∃ s, adds D s t) ↔ adds D (core t D) t := by
  constructor
  · rintro ⟨s,h⟩ y
    constructor
    · intro hy
      obtain ⟨d,hd,x,hx,e⟩ := (h y).mp hy
      exact ⟨d,hd,x,fun a ha => (h _).mpr ⟨a,ha,x,hx,rfl⟩,e⟩
    rintro ⟨d,hd,x,hx,rfl⟩
    exact hx d hd
  exact fun h => ⟨_,h⟩

theorem endpoints (D : Finset ℝ) (t : Set ℝ) (y : ℝ) :
    offset t D y ↔ ∃ d ∈ D, ∃ x ∈ t, y = d+x := by
  constructor
  · rintro ⟨d,hd,h⟩
    exact ⟨d,hd,_,h,by ring⟩
  rintro ⟨d,hd,x,hx,rfl⟩
  exact ⟨d,hd,by simpa⟩

theorem stem (D : Finset ℝ) (s t : Set ℝ) (h : adds D s t) (c y : ℝ) :
    (∃ a ∈ D.image (fun d => c+d), y-a ∈ s) ↔ y-c ∈ t := by
  rw [h]
  constructor
  · rintro ⟨a,ha,hh⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    exact ⟨d,hd,_,hh,by ring⟩
  rintro ⟨d,hd,x,hx,e⟩
  exact ⟨c+d,mem_image.mpr ⟨d,hd,rfl⟩,by rwa [show y-(c+d)=x by linarith]⟩

end StemShift
