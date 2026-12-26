module
public import StemShift.Connect
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StemShift
open Finset
open scoped Classical

variable {S T K V : Type}

theorem relations (root : S → ℝ) (down : T → ℝ) (table : K → Set ℝ)
    (shift : uniformShift table)
    (arms : ∀ i, ∃ k, 0 ∈ table k ∧ ∃ b : Finset T, ∀ d ∈ table k, 0 < d →
      ∃ a : Finset T, root i + ∑ j ∈ b, down j = ∑ j ∈ a, down j) :
    ∃ A B : S → Finset T, ∀ i, root i = signed down (A i) (B i) := by
  obtain ⟨d,hd,h⟩ := shift
  have w (i : S) : ∃ a b : Finset T, root i = signed down a b := by
    obtain ⟨k,hk,b,g⟩ := arms i
    obtain ⟨a,eq⟩ := g d (h k hk) hd
    exact ⟨a,b,eq_sub_of_add_eq eq⟩
  choose A B f using w
  exact ⟨A,B,f⟩

theorem independent (s : Finset S) (A B : S → Finset T) (c : S → ℝ)
    (h : ∀ (x : S → ℝ) (y : T → ℝ),
      ∑ i ∈ s, c i * (x i - signed y (A i) (B i)) = 0) :
    ∀ j ∈ s, c j = 0 := by
  intro j hj
  simpa [signed, mul_ite, hj] using h (fun i => if i = j then 1 else 0) (fun _ => 0)

theorem extreme (table : K → Set ℝ) (key : K) (p : ℝ) (base : 0 ∈ table key)
    (bound : ∀ d ∈ table key, d+p ≤ p) : ¬ uniformShift table := by
  rintro ⟨d,hd,h⟩
  linarith [bound d (h key base)]

theorem descendant (D : Finset ℝ) (s t : Set ℝ) (h : adds D s t)
    (z : 0 ∈ D) (d : ℝ) (pos : 0 < d) (hd : d ∈ D) (y : ℝ) (hy : y ∈ t) :
    ∃ x ∈ t, x ≠ y := by
  obtain ⟨a,ha,b,hb,eq⟩ := (h y).mp hy
  by_cases e : b = y
  · exact ⟨d+b,(h _).mpr ⟨d,hd,b,hb,rfl⟩,by linarith⟩
  exact ⟨b,(h _).mpr ⟨0,z,b,hb,by ring⟩,e⟩

theorem singleRow (B : Block K) (k : K) (r : ℝ) (row : B.right k = {r})
    (a : ℝ) (ha : a ∈ B.src) : B.send a = a := by
  obtain ⟨z,_,h⟩ := rows B _ (B.lands a ha)
  by_contra ne
  have pos := sub_pos.mpr (lt_of_le_of_ne (B.order a ha) ne)
  obtain ⟨x,hx,contra⟩ := descendant _ _ _ (h k) z _ pos
    (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,rfl⟩) r (by simp [row])
  exact contra (by simpa [row] using hx)

end StemShift
