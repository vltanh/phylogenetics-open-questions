module

public import LocusQuartets.RootModel

set_option autoImplicit false

@[expose] public section

namespace LocusQuartets.Kingman

open Root

/-- The retained bits must include all focal carriers and all possible
witnesses to hidden paralogy. -/
structure Supports (p : Pattern) (b : ℕ) : Prop where
  x : b &&& p.x = p.x
  y : b &&& p.y = p.y
  z : b &&& p.z = p.z
  w : b &&& p.w = p.w
  hidden : ∀ i j, p.hidden (i &&& b) (j &&& b) = p.hidden i j

theorem doubles_support : Supports doubles 255 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro i j
  simp only [doubles, Nat.and_assoc]
  rfl

theorem central_support : Supports central 63 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro i j
  simp only [central, Nat.and_assoc]
  rfl

variable {p : Pattern} {b : ℕ}

theorem Supports.colors_eq (h : Supports p b) (i : ℕ) :
    colors p (i &&& b) = colors p i := by
  simp only [colors, present, Nat.and_assoc, h.x, h.y, h.z, h.w]

theorem Supports.choices_eq (h : Supports p b) (i : ℕ) :
    choices p (i &&& b) = choices p i := by
  simp only [choices, Nat.and_assoc, h.x, h.y, h.z, h.w]

theorem Supports.pairing_eq (h : Supports p b) (i : ℕ) :
    pairing p (i &&& b) = pairing p i := by
  simp only [pairing, present, Nat.and_assoc, h.x, h.y, h.z]
  rfl

theorem Supports.spec_eq (h : Supports p b) (i j : ℕ) :
    spec p (i &&& b) (j &&& b) = spec p i j := by
  simp only [spec, ← Nat.and_or_distrib_right, h.colors_eq, h.hidden]

theorem Supports.accepts_eq (h : Supports p b) (s : Split) (i j e : ℕ) :
    accepts p s (i &&& b) (j &&& b) e = accepts p s i j e := by
  simp only [accepts, h.colors_eq, h.pairing_eq]

def contract : Option Tree → Option Tree → Option Tree
  | none, t => t
  | some t, none => some t
  | some l, some r => some (.join l r)

/-- Restrict the root genealogy to the retained slots, suppressing unary nodes. -/
def prune (b : ℕ) : Tree → Option Tree
  | .leaf i => if i &&& b = 0 then none else some (.leaf (i &&& b))
  | .join l r => contract (prune b l) (prune b r)

def maskOf : Option Tree → ℕ
  | none => 0
  | some t => t.mask

theorem mask_contract (l r : Option Tree) :
    maskOf (contract l r) = maskOf l ||| maskOf r := by
  cases l <;> cases r <;> simp [contract, maskOf, Tree.mask]

theorem mask_prune (b : ℕ) (t : Tree) :
    maskOf (prune b t) = t.mask &&& b := by
  induction t with
  | leaf i => by_cases h : i &&& b = 0 <;> simp [prune, maskOf, Tree.mask, h]
  | join l r hl hr => rw [prune, mask_contract, hl, hr, Tree.mask, Nat.and_or_distrib_right]

def scoreOf (p : Pattern) (agg : Bool) (s : Split) : Option Tree → ℕ → ℕ → ℕ
  | none, _, _ => 0
  | some t, e, w => score p agg s t e w

private theorem score_contract (p : Pattern) (agg : Bool) (s : Split)
    (l r : Option Tree) (e w : ℕ) :
    scoreOf p agg s (contract l r) e w =
      if spec p (maskOf l) (maskOf r) then
        (if accepts p s (maskOf l) (maskOf r) e then
          if agg then 1 else w * choices p (maskOf l) * choices p (maskOf r)
        else 0) +
        scoreOf p agg s l (e + colors p (maskOf r)) (w * choices p (maskOf r)) +
        scoreOf p agg s r (e + colors p (maskOf l)) (w * choices p (maskOf l))
      else scoreOf p agg s l e w + scoreOf p agg s r e w := by
  have c : colors p 0 = 0 := by simp [colors, present]
  have u : choices p 0 = 1 := by simp [choices, show size 0 = 0 by decide]
  cases l <;> cases r
  · simp [contract, scoreOf, maskOf, accepts, c]
  · simp [contract, scoreOf, maskOf, accepts, c, u]
  · simp [contract, scoreOf, maskOf, accepts, c, u]
  · rfl

/-- Deletion of neutral lineages preserves the score on every rooted tree.
An unmarked lineage involved in a tag must be kept. -/
theorem score_prune (h : Supports p b) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ) :
    scoreOf p agg s (prune b t) e w = score p agg s t e w := by
  induction t generalizing e w with
  | leaf i =>
    rw [prune]
    split <;> rfl
  | join l r hl hr =>
    simp only [prune, score_contract, mask_prune, h.spec_eq, h.colors_eq, h.choices_eq,
      h.accepts_eq, hl, hr, score]

end LocusQuartets.Kingman
