module
public import StemShift.Factor
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StemShift
open Finset
open scoped Classical

variable {S T K V : Type}

theorem assemble (s : Set V) (R : V → V → Prop) (part : S → Set V)
    (child : S → T) (many : ∀ i, ∃ j, child i ≠ child j)
    (cover : ∀ v ∈ s, ∃ i, v ∈ part i)
    (inside : ∀ i, connects (part i) R)
    (cross : ∀ i j, child i ≠ child j → ∃ x ∈ part i, ∃ y ∈ part j, R x y) :
    connects s R := by
  intro C edge a ha b hb
  obtain ⟨i,hi⟩ := cover a ha
  obtain ⟨j,hj⟩ := cover b hb
  have pair (p q : S) (ne : child p ≠ child q) (x y : V)
      (hx : x ∈ part p) (hy : y ∈ part q) : C x ↔ C y := by
    obtain ⟨u,hu,v,hv,h⟩ := cross p q ne
    exact (inside p C edge x hx u hu).trans ((edge u v h).trans (inside q C edge v hv y hy))
  by_cases e : child i = child j
  · obtain ⟨k,hk⟩ := many i
    obtain ⟨_,_,v,hv,_⟩ := cross i k hk
    exact (pair i k hk _ _ hi hv).trans (pair j k (e ▸ hk) _ _ hj hv).symm
  exact pair i j e _ _ hi hj

theorem overlap (s : Set V) (R : V → V → Prop) (connected : connects s R)
    (blue red : V → Prop) (a b : V) (ha : a ∈ s) (hb : b ∈ s)
    (ba : blue a) (rb : red b)
    (cover : ∀ u v, R u v → (blue u ∧ blue v) ∨ (red u ∧ red v)) :
    ∃ x, blue x ∧ red x := by
  by_contra! h
  have same (u v : V) (e : R u v) : blue u ↔ blue v := by
    rcases cover u v e with p|p
    · exact iff_of_true p.1 p.2
    exact iff_of_false (fun t => h _ t p.1) (fun t => h _ t p.2)
  exact h b ((connected blue same a ha b hb).mp ba) rb

theorem collision (D : Finset ℝ) (src : K → Set ℝ) (tgt : Set (K × ℝ))
    (R : (K × ℝ) → (K × ℝ) → Prop) (conn : connects tgt R)
    (a b : K × ℝ) (ha : a ∈ tgt) (hb : b ∈ tgt)
    (zero : a.2 ∈ src a.1)
    (other : ∃ d ∈ D, 0 < d ∧ b.2-d ∈ src b.1)
    (cover : ∀ u v, R u v → ∃ d ∈ D, 0 ≤ d ∧ u.2-d ∈ src u.1 ∧ v.2-d ∈ src v.1) :
    ∃ x z, z ∈ src x ∧ ∃ d ∈ D, 0 < d ∧ z-d ∈ src x := by
  let blue := fun u : K × ℝ => u.2 ∈ src u.1
  let red := fun u : K × ℝ => ∃ d ∈ D, 0 < d ∧ u.2-d ∈ src u.1
  have h (u v : K × ℝ) (e : R u v) :
      (blue u ∧ blue v) ∨ (red u ∧ red v) := by
    obtain ⟨d,hd,hp,hu,hv⟩ := cover _ _ e
    rcases eq_or_lt_of_le hp with eq|lt
    · left
      subst d
      simpa [blue] using And.intro hu hv
    exact Or.inr ⟨⟨d,hd,lt,hu⟩,d,hd,lt,hv⟩
  obtain ⟨u,hu,hh⟩ := overlap tgt R conn blue red a b ha hb zero other h
  exact ⟨_,_,hu,hh⟩

end StemShift
