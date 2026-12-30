module

public import LocusQuartets.KingmanScore

set_option autoImplicit false

@[expose] public section

namespace LocusQuartets.Kingman

open Root

/-- A subtree representing at most two focal species contains no anchor,
regardless of the marks supplied by its ancestors. -/
theorem score_small (p : Pattern) (agg : Bool) (s : Split) (t : Tree)
    (h : colors p t.mask ≤ 2) (e w : ℕ) : score p agg s t e w = 0 := by
  induction t generalizing e w with
  | leaf => rfl
  | join l r hl hr =>
    rw [Tree.mask] at h
    have hx := hl ((colors_left p _ _).trans h)
    have hy := hr ((colors_right p _ _).trans h)
    simp only [score, hx, hy, add_zero]
    split
    next hs =>
      rw [spec_colors hs] at h
      have hn : accepts p s l.mask r.mask e ≠ true := by
        simp only [Ne, accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        omega
      exact ite_eq_right hn
    rfl

/-- Replacing a lineage by its descendant gene copies respects the marked
multiplicities and all hidden conflicts between lineages. -/
structure Descendants (p q : Pattern) (φ : ℕ → ℕ) : Prop where
  union : ∀ a b, φ (a ||| b) = φ a ||| φ b
  x : ∀ a, size (φ a &&& q.x) = size (a &&& p.x)
  y : ∀ a, size (φ a &&& q.y) = size (a &&& p.y)
  z : ∀ a, size (φ a &&& q.z) = size (a &&& p.z)
  w : ∀ a, size (φ a &&& q.w) = size (a &&& p.w)
  hidden : ∀ a b, q.hidden (φ a) (φ b) = p.hidden a b

/-- Replace each leaf by a genealogy carrying precisely its descendants.
The children may be reordered at any internal vertex. -/
inductive Refines (p : Pattern) (φ : ℕ → ℕ) : Tree → Tree → Prop where
  | leaf {i : ℕ} {t : Tree} (hm : t.mask = φ i) (hc : colors p i ≤ 2) :
      Refines p φ (.leaf i) t
  | join {l r u v : Tree} (hl : Refines p φ l u) (hr : Refines p φ r v) :
      Refines p φ (.join l r) (.join u v)
  | swap {l r u v : Tree} (h : Refines p φ (.join l r) (.join u v)) :
      Refines p φ (.join l r) (.join v u)

variable {p q : Pattern} {φ : ℕ → ℕ} {t u : Tree}

theorem Refines.mask (h : Descendants p q φ) (ht : Refines p φ t u) :
    u.mask = φ t.mask := by
  induction ht with
  | leaf hm _ => exact hm
  | join _ _ hl hr => rw [Tree.mask, Tree.mask, h.union, hl, hr]
  | swap _ ih => rw [Tree.mask, Nat.or_comm]; exact ih

private theorem present_size {a b i j : ℕ} (h : size (a &&& i) = size (b &&& j)) :
    present a i = present b j := by
  have hz (m : ℕ) : m = 0 ↔ size m = 0 := by
    rw [← lineages_card, Finset.card_eq_zero, ← lineages_zero, lineages.injective.eq_iff]
  simp only [present, beq_iff_eq, hz (a &&& i), hz (b &&& j), h]

theorem Descendants.colors (h : Descendants p q φ) (a : ℕ) :
    Root.colors q (φ a) = Root.colors p a := by
  rw [Root.colors, Root.colors, present_size (h.x a), present_size (h.y a),
    present_size (h.z a), present_size (h.w a)]

theorem Descendants.choices (h : Descendants p q φ) (a : ℕ) :
    Root.choices q (φ a) = Root.choices p a := by
  rw [Root.choices, Root.choices, h.x, h.y, h.z, h.w]

theorem Descendants.spec (h : Descendants p q φ) (a b : ℕ) :
    Root.spec q (φ a) (φ b) = Root.spec p a b := by
  simp only [Root.spec, ← h.union, h.colors, h.hidden]

theorem Descendants.accepts (h : Descendants p q φ) (s : Split) (a b e : ℕ) :
    Root.accepts q s (φ a) (φ b) e = Root.accepts p s a b e := by
  have pairing_eq (m : ℕ) : pairing q (φ m) = pairing p m := by
    simp only [pairing, present_size (h.x m), present_size (h.y m), present_size (h.z m)]
  simp only [Root.accepts, h.colors, pairing_eq]

/-- A daughter constrained to coalesce below the root can be replaced by
its single ancestral lineage when at most two focal species descend from it. -/
theorem Refines.score (h : Descendants p q φ) (ht : Refines p φ t u)
    (agg : Bool) (s : Split) (e w : ℕ) :
    Root.score q agg s u e w = Root.score p agg s t e w := by
  induction ht generalizing e w with
  | leaf hm hc =>
    exact score_small _ _ _ _ (by rw [hm, h.colors]; exact hc) _ _
  | join hl hr ihl ihr =>
    simp only [Root.score, hl.mask h, hr.mask h, h.spec, h.colors, h.choices, h.accepts, ihl, ihr]
  | swap _ ih => rw [score_swap, ih]

end LocusQuartets.Kingman
