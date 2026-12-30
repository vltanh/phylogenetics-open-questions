module

public import StrictTransfer.RouteDefs
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace StrictTransfer.Proof
open Finset

variable {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k)
    {L : Type*} (leaf : L → V)

theorem stationary (ht : TreeOrder V) {gap : V → ℕ} (hg : Calendar w gap)
    (x : V) (s : Finset L) (ha : ∀ i, ¬ onRoute leaf x s (w i).1)
    (t : L) (hmem : t ∈ s) (hx : leaf t ≤ x) (n : ℕ) (hn : n ≤ gap x) :
    location w (leaf t) n = leaf t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnk : n < k := lt_of_lt_of_le hn (hg.1 x)
    let i : Fin k := ⟨n,hnk⟩
    have hne : ¬ x ≤ (w i).1 := fun e =>
      (show i.val < gap x from hn).not_ge ((hg.2.1 e).trans (hg.2.2 i _ (Or.inl rfl)).1)
    have hr : ¬ leaf t ≤ (w i).1 := by
      intro he
      have hlt := lt_of_le_not_ge ((ht _ _ _ he hx).resolve_right hne) hne
      exact ha i ⟨hlt,t,hmem,he⟩
    rw [location, dite_eq_left hnk, ih (le_trans (Nat.le_succ n) hn), jump, ite_eq_right hr]

variable [Fintype V] [Fintype L] [DecidableEq L]

omit [Fintype V] [DecidableEq L] in
theorem unchanged (ht : TreeOrder V) {gap : V → ℕ} (hg : Calendar w gap)
    (x : V) (s : Finset L) (ha : ∀ i, ¬ onRoute leaf x s (w i).1)
    (y : V) (hxy : y ≤ x) (t : L) (hs : t ∈ s) (hx : leaf t ≤ x) :
    t ∈ atVertex w leaf gap y ↔ leaf t ≤ y := by
  simp only [atVertex, mem_filter, mem_univ, true_and]
  rw [stationary w leaf ht hg x s ha t hs hx _ (hg.2.1 hxy)]

theorem obstruction (ht : TreeOrder V) (root : V) (goal : Finset (Finset L))
    (he : Displays w leaf root goal) (x y : V) (hy : y ≤ x) (a b c : L)
    (ha : leaf a ≤ y) (hb : leaf b ≤ y) (hc : leaf c ≤ x) (hcy : ¬ leaf c ≤ y)
    (miss : ∀ C ∈ goal, a ∈ C → b ∈ C → c ∈ C) :
    ∃ i, onRoute leaf x {a,b,c} (w i).1 := by
  obtain ⟨_,g,hg,eg⟩ := he
  by_contra h
  have h₀ : ∀ i, ¬ onRoute leaf x {a,b,c} (w i).1 := fun i e => h ⟨i,e⟩
  have eq := unchanged w leaf ht hg x {a,b,c} h₀ y hy
  have a₀ := (eq a (by simp) (ha.trans hy)).2 ha
  have b₀ := (eq b (by simp) (hb.trans hy)).2 hb
  have hC : atVertex w leaf g y ∈ goal := by
    rw [← eg, family, mem_erase]
    exact ⟨ne_empty_iff_nonempty.mpr ⟨a,a₀⟩,
      mem_union_left _ (mem_image_of_mem _ (mem_univ y))⟩
  exact hcy ((eq c (by simp) hc).1 (miss _ hC a₀ b₀))

omit [PartialOrder V] [DecidableLE V] [Fintype V] in
theorem packing {I : Type*} [Fintype I] (path : I → V → Prop)
    (hd : ∀ i j x, path i x → path j x → i = j)
    (hh : ∀ p, ∃ i : Fin k, path p (w i).1) : Fintype.card I ≤ k := by
  let f (p : I) := Classical.choose (hh p)
  have h (p : I) : path p (w (f p)).1 := Classical.choose_spec (hh p)
  have hf : Function.Injective f := by
    intro a b e
    exact hd a b _ ((congrArg (fun j => path a (w j).1) e).mp (h a)) (h b)
  simpa using Fintype.card_le_of_injective f hf

end StrictTransfer.Proof
