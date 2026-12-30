module

public import TomCompletion.Defs
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace TomCompletion
variable {V : Type*} [SemilatticeInf V]

theorem inf_upper_covers {v p q : V} (hp : v ⋖ p) (hq : v ⋖ q) (hpq : p ≠ q) :
    p ⊓ q = v := by
  rcases hp.eq_or_eq (le_inf hp.le hq.le) inf_le_left with h | h
  · exact h
  · have hp_le_q : p ≤ q := h ▸ inf_le_right
    rcases hq.eq_or_eq hp.le hp_le_q with h' | h'
    · exact False.elim (hp.ne h'.symm)
    · exact False.elim (hpq h')

theorem inf_four_choices (hb : BreadthTwo (V := V)) (a b c d : V) :
    ((a ⊓ b) ⊓ c) ⊓ d = a ⊓ b ∨
    ((a ⊓ b) ⊓ c) ⊓ d = a ⊓ c ∨
    ((a ⊓ b) ⊓ c) ⊓ d = a ⊓ d ∨
    ((a ⊓ b) ⊓ c) ⊓ d = b ⊓ c ∨
    ((a ⊓ b) ⊓ c) ⊓ d = b ⊓ d ∨
    ((a ⊓ b) ⊓ c) ⊓ d = c ⊓ d := by
  rcases hb (a ⊓ b) c d with h | h | h
  · rcases hb a b c with h' | h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans h'))))
  · rcases hb a b d with h' | h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr (Or.inr (Or.inl (h.trans h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h.trans h')))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- Every vertex, including zero-weight hybrids, is an MRCA of two base observations. -/
theorem pair_coverage [Fintype V] [OrderBot V] {X : Set V}
    (hb : BreadthTwo (V := V)) (hX : Base X) (v : V) :
    ∃ p : Candidate X, pairVertex p = v := by
  classical
  refine wellFounded_gt.induction v (C := fun w => ∃ p : Candidate X, pairVertex p = w) ?_
  intro w ih
  by_cases hw : w ∈ X
  · exact ⟨(⟨w, hw⟩, ⟨w, hw⟩), inf_idem w⟩
  · obtain ⟨p, q, hp, hq, hpq⟩ := hX.2 w hw
    obtain ⟨⟨a, b⟩, hab⟩ := ih p hp.lt
    obtain ⟨⟨c, d⟩, hcd⟩ := ih q hq.lt
    have heq : ((a.val ⊓ b.val) ⊓ c.val) ⊓ d.val = w := by
      rw [inf_assoc (a.val ⊓ b.val) c.val d.val]
      change pairVertex (a, b) ⊓ pairVertex (c, d) = w
      rw [hab, hcd, inf_upper_covers hp hq hpq]
    rcases inf_four_choices hb a.val b.val c.val d.val with h | h | h | h | h | h
    · exact ⟨(a, b), h.symm.trans heq⟩
    · exact ⟨(a, c), h.symm.trans heq⟩
    · exact ⟨(a, d), h.symm.trans heq⟩
    · exact ⟨(b, c), h.symm.trans heq⟩
    · exact ⟨(b, d), h.symm.trans heq⟩
    · exact ⟨(c, d), h.symm.trans heq⟩

theorem rankGap_mono {H : V → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hg : RankGap H δ) :
    Monotone H := by
  intro v w hvw
  rcases eq_or_lt_of_le hvw with rfl | hlt
  · exact le_rfl
  · have := hg v w hlt
    linarith

theorem rankGap_strictMono {H : V → ℝ} {δ : ℝ} (hδ : 0 < δ) (hg : RankGap H δ) :
    StrictMono H := by
  intro v w hvw
  have := hg v w hvw
  linarith

end TomCompletion
