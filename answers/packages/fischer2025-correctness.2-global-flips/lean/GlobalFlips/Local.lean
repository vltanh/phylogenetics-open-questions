module
public import GlobalFlips.Messages
public import GlobalFlips.Range
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GlobalFlips
open Finset
open scoped Classical

theorem vertex (a b c : Msg) :
    conflict b c + conflict a (joinMsg b c) =
      classC 0 a b c + classC 1 a b c + classD a b c ∧
    incident 0 1 a b c = classC 1 a b c + classD a b c ∧
    incident 1 0 a b c = classC 0 a b c + classD a b c ∧
    ∀ p : Fin 2, let q : Msg := p.castSucc
                 incident q 2 a b c = 2*classC q a b c + classE q a b c ∧
                 incident 2 q a b c = classB q a b c + 2*classE q a b c ∧
                 (0 < incident q q a b c → freq q a b c = 3 ∨ classB q a b c = 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem associative (z : ℤ) (a b c : ℤ × ℤ) :
    combine z (combine z a b) c = combine z a (combine z b c) ∧
    combine z a b = combine z b a := by
  constructor <;> apply Prod.ext <;> simp [combine] <;> ring

theorem shift {n : ℕ} (p : Fin n → Bool) (i : Fin n) :
    weight (swapAt p i) - weight p = if p i then -1 else 1 := by
  unfold weight
  rw [← sum_sub_distrib, sum_eq_single i]
  · cases hi : p i <;> simp [swapAt, hi]
  · intro j _ h
    simp [swapAt, h]
  · simp

theorem separate {n : ℕ} (p : Fin n → Bool) (i j : Fin n) (ne : i ≠ j)
    (hl : large (swapAt p i)) (hc : compatible (swapAt p i) (swapAt p j)) :
    weight (swapAt p i) + 2 = weight (swapAt p j) ∨
    weight (swapAt p j) + 2 = weight (swapAt p i) := by
  have diff : p i ≠ p j := by
    intro h
    obtain ⟨a,b,m⟩ := hc
    have hi := m i
    have hj := m j
    simp only [swapAt, ↓reduceIte, ne, ne.symm, h] at hi hj
    have e : a = b := by
      revert hi hj
      cases a <;> cases b <;> cases p j <;> decide
    subst b
    obtain ⟨u,v,uv,hu,hv⟩ := hl a
    have r (k) (hk : swapAt p i k = a) : k = i ∨ k = j := by
      by_contra! z
      have f := m k
      simp [swapAt, z.1, z.2] at hk f
      exact f hk
    have z : swapAt p i i ≠ swapAt p i j := by simp [swapAt, ne.symm, h]
    rcases r u hu with rfl|rfl <;> rcases r v hv with rfl|rfl <;> grind
  have h := shift p i
  have k := shift p j
  split_ifs at h k <;> first | omega | simp_all

theorem fromSplits {X : Type*} [Fintype X] {n : ℕ}
    (F : Fin n → Equiv.Perm X) (f : X → Fin n → Bool) (t s : X → ℤ)
    (inv : ∀ i x, F i (F i x) = x) (flip : ∀ i x, f (F i x) = swapAt (f x) i)
    (T : TreeData F (weight ∘ f) t) (S : TreeData F (weight ∘ f) s)
    (base : ∀ x, t x = 0 → s x = 0) (diff : ∃ x, active t s x)
    (equal : ∀ j, shortfall t j = shortfall s j)
    (big : ∀ x, active t s x → large (f x))
    (comp : ∀ x y, t x = 1 → t y = 1 → compatible (f x) (f y)) :
    Input F (weight ∘ f) t s := by
  refine ⟨inv,T,S,base,diff,equal,?_⟩
  intro x _ i j ne a b
  have ha := big _ a
  have hb := comp _ _ a.1 b.1
  simp only [Function.comp_apply, flip] at ha hb ⊢
  exact separate (f x) i j ne ha hb

end GlobalFlips
