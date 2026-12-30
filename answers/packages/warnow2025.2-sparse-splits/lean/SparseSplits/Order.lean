module
public import SparseSplits.Ring
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

variable {n : ℕ} {p : ℕ → ℕ}

private lemma pos_of (hp : Layout n p) (h0 : p 0 = 0) {x : ℕ} (hx : x < n)
    (pos : 0 < x) : 0 < p x :=
  Nat.pos_of_ne_zero fun h => (Nat.ne_of_gt pos) (hp.inj x 0 hx (by omega) (h.trans h0.symm))

private lemma prefix_cut (hp : Layout n p) (h0 : p 0 = 0) (h1 : p 1 = 1)
    {i : ℕ} (hi : 3 ≤ i) (top : i ≤ n-4)
    (hs : stepCut n p (Icc 1 i)) {x : ℕ} (hx : x < n) (pos : 0 < x) :
    x ≤ i ↔ p x ≤ i := by
  obtain ⟨k,lo,up,h | h⟩ := hs
  · have e : (Icc 1 i).card = (Icc 1 k).card := by
      apply card_bij (fun x _ => p x)
      · intro y hy
        have a := mem_Icc.mp hy
        have py := pos_of hp h0 (x := y) (by omega) (by omega)
        exact mem_Icc.mpr ⟨py,(h y (by omega) py).mp hy⟩
      · intro y hy z hz eq
        have a := mem_Icc.mp hy
        have b := mem_Icc.mp hz
        exact hp.inj _ _ (by omega) (by omega) eq
      · intro y hy
        obtain ⟨l,r⟩ := mem_Icc.mp hy
        obtain ⟨z,hz,rfl⟩ := hp.onto y (by omega)
        exact ⟨z,(h z hz l).mpr r,rfl⟩
    have eq : i = k := by simpa [Nat.card_Icc] using e
    subst k
    simpa [mem_Icc,show 1 ≤ x from pos] using h x hx (pos_of hp h0 hx pos)
  · have a := (h 1 (by omega) (by omega)).mp (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    omega

lemma forward (hn : 6 ≤ n) (hp : Layout n p) (h0 : p 0 = 0)
    (h1 : p 1 = 1) (h2 : p 2 = 2) (last : p (n-1) = n-1) (prev : p (n-2) = n-2)
    (h : ∀ S ∈ certificate n, stepCut n p S) :
    ∀ x, x < n → p x = x := by
  intro x hx
  by_cases trivial : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = n-1 ∨ x = n-2
  · rcases trivial with rfl|rfl|rfl|rfl|rfl <;> assumption
  have bounded : 3 ≤ p x ∧ p x ≤ n-3 := by
    have ne (a : ℕ) (ha : a < n) (e : p a = a) (dif : x ≠ a) : p x ≠ a :=
      fun eq => dif (hp.inj _ _ hx ha (eq.trans e.symm))
    have l := pos_of hp h0 hx (by omega)
    have b := ne 1 (by omega) h1 (by omega)
    have c := ne 2 (by omega) h2 (by omega)
    have d := ne (n-1) (by omega) last (by omega)
    have e := ne (n-2) (by omega) prev (by omega)
    have t := hp.lt x hx
    omega
  have cuts (i : ℕ) (l : 3 ≤ i) (r : i ≤ n-4) : x ≤ i ↔ p x ≤ i :=
    prefix_cut hp h0 h1 l r
      (h _ (mem_union_right _ (mem_image.mpr ⟨i,mem_Icc.mpr ⟨l,r⟩,rfl⟩))) hx (by omega)
  rcases lt_trichotomy (p x) x with lt|eq|gt
  · have := (cuts (p x) (by omega) (by omega)).mpr le_rfl
    omega
  · exact eq
  · have := (cuts x (by omega) (by omega)).mp le_rfl
    omega

end SparseSplits
