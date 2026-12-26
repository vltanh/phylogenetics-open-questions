module
public import WernQuartets.SelectorDefs
public import WernQuartets.Basic
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset
open scoped Classical
namespace LocalSelect

variable {n : ℕ} {a b c d : Fin n}

def form (r : Fin n → ℕ) (a b c d : Fin n) : Prop :=
  max (r a) (r b) < min (r c) (r d) ∨ max (r c) (r d) < min (r a) (r b)

def source (a b c d : Fin n) : Prop :=
  (form geneticRank a b c d ∨ form leftRank a b c d) ∨ form rightRank a b c d

lemma resolve_source (ap : Apart a b c d) :
    resolve (cycleSupport n) a b c d ↔ source a b c d :=
  resolve_quad _ ap

lemma form_flip (r : Fin n → ℕ) :
    form r a b c d ↔ form r b a c d := by
  simp only [form,max_comm (r a),min_comm (r a)]

lemma form_swap (r : Fin n → ℕ) :
    form r a b c d ↔ form r c d a b := by
  unfold form
  exact or_comm

lemma form_reverse (r : Fin n → ℕ) :
    form r a b c d ↔ form r a b d c := by
  simp only [form,max_comm (r c),min_comm (r c)]

private lemma source_flip : source a b c d ↔ source b a c d := by
  unfold source
  rw [form_flip geneticRank,form_flip leftRank,form_flip rightRank]

private lemma source_reverse : source a b c d ↔ source a b d c := by
  unfold source
  rw [form_reverse geneticRank,form_reverse leftRank,form_reverse rightRank]

private lemma source_swap : source a b c d ↔ source c d a b := by
  unfold source
  rw [form_swap geneticRank,form_swap leftRank,form_swap rightRank]

lemma source_parallel {w x y z : Fin n} (par : parallelPairs a b c d w x y z)
    (e : source a b c d) : source w x y z := by
  rcases par with ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ |
    ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
  · exact e
  · exact source_reverse.mp e
  · exact source_flip.mp e
  · exact source_flip.mp (source_reverse.mp e)
  · exact source_swap.mp e
  · exact source_reverse.mp (source_swap.mp e)
  · exact source_flip.mp (source_swap.mp e)
  · exact source_flip.mp (source_reverse.mp (source_swap.mp e))

lemma form_parallel {w x y z : Fin n} (par : parallelPairs a b c d w x y z)
    (e : form geneticRank w x y z) : form geneticRank a b c d := by
  rcases par with ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ |
    ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
  all_goals unfold form at *
  all_goals omega

def clash (a b c d : Fin n) : Prop :=
  (source a b c d ∧ source a c b d) ∨ (source a b c d ∧ source a d b c) ∨
    (source a c b d ∧ source a d b c)

lemma clash_iff (ap : Apart a b c d) :
    conflict (cycleSupport n) a b c d ↔ clash a b c d := by
  simp only [conflict, clash, resolve_source ap, resolve_source (a := a) (b := c)
    (c := b) (d := d) (by grind [Apart]), resolve_source (a := a) (b := d)
    (c := b) (d := c) (by grind [Apart])]

private lemma clash_flip : clash a b c d ↔ clash b a c d := by
  unfold clash
  rw [source_flip (a := a) (b := b),source_swap (a := b) (b := c),
    source_swap (a := b) (b := d)]
  tauto

private lemma clash_move : clash a b c d ↔ clash a c b d := by
  unfold clash
  rw [source_reverse (a := a) (b := d) (c := b)]
  tauto

private lemma clash_reverse : clash a b c d ↔ clash a b d c := by
  unfold clash
  rw [source_reverse (a := a) (b := b)]
  tauto

lemma plain (ha : 2 ≤ a.val) (hb : 2 ≤ b.val) (hc : 2 ≤ c.val) (hd : 2 ≤ d.val) :
    source a b c d ↔ form geneticRank a b c d := by
  simp [source,form,geneticRank,leftRank,rightRank,max_lt_iff,lt_min_iff,
    show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, not_lt.mpr ha,
    show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, not_lt.mpr hb,
    show c.val ≠ 0 by omega, show c.val ≠ 1 by omega, not_lt.mpr hc,
    show d.val ≠ 0 by omega, show d.val ≠ 1 by omega, not_lt.mpr hd]
  omega

private lemma no_clash (ha : 2 ≤ a.val) (hb : 2 ≤ b.val) (hc : 2 ≤ c.val) (hd : 2 ≤ d.val) :
    ¬clash a b c d := by
  simp only [clash, plain ha hb hc hd, plain ha hc hb hd, plain ha hd hb hc,
    form, max_lt_iff, lt_min_iff]
  omega

private lemma extreme (ha : a.val < 2) (hb : 2 ≤ b.val) (hc : 2 ≤ c.val) (hd : 2 ≤ d.val)
    (e : b.val < c.val ∧ b.val < d.val ∨ c.val < b.val ∧ d.val < b.val) :
    source a b c d := by
  rcases e with e | e
  · left
    right
    unfold form leftRank
    omega
  · right
    simp only [form,rightRank,ha,ite_true,not_lt.mpr hb,not_lt.mpr hc,not_lt.mpr hd,
      ite_false, max_lt_iff, lt_min_iff]
    omega

private lemma single (ap : Apart a b c d) (ha : a.val < 2)
    (hb : 2 ≤ b.val) (hc : 2 ≤ c.val) (hd : 2 ≤ d.val) : clash a b c d := by
  have eb := extreme ha hb hc hd
  have ec := extreme ha hc hb hd
  have ed := extreme ha hd hb hc
  unfold Apart at ap
  unfold clash
  grind

lemma opposite (ha : a.val < 2) (hb : b.val < 2) (hc : 2 ≤ c.val) (hd : 2 ≤ d.val)
    (e : source a c b d) : form geneticRank a c b d := by
  rcases e with (e | e) | e
  · exact e
  · unfold form leftRank at e
    omega
  · simp only [form,rightRank,ha,hb,ite_true,not_lt.mpr hc,not_lt.mpr hd,ite_false,
      max_lt_iff,lt_min_iff] at e
    omega

private lemma double (ap : Apart a b c d) (ha : a.val < 2) (hb : b.val < 2) :
    clash a b c d := by
  unfold Apart at ap
  have hc : 2 ≤ c.val := by omega
  have hd : 2 ≤ d.val := by omega
  have src : source a b c d := by
    left
    right
    unfold form leftRank
    omega
  have choice : form geneticRank a c b d ∨ form geneticRank a d b c := by
    simp only [form,geneticRank,max_lt_iff,lt_min_iff,
      show c.val ≠ 0 by omega, show c.val ≠ 1 by omega, show d.val ≠ 0 by omega,
      show d.val ≠ 1 by omega, ite_false]
    split_ifs <;> omega
  rcases choice with e | e
  · exact .inl ⟨src,.inl (.inl e)⟩
  · exact .inr (.inl ⟨src,.inl (.inl e)⟩)

private lemma bottom_first (ap : Apart a b c d) (ha : a.val < 2) : clash a b c d := by
  by_cases hb : b.val < 2
  · exact double ap ha hb
  by_cases hc : c.val < 2
  · exact clash_move.mpr (double (by grind [Apart]) ha hc)
  by_cases hd : d.val < 2
  · exact clash_reverse.mpr (clash_move.mpr (double (by grind [Apart]) ha hd))
  exact single ap ha (by omega) (by omega) (by omega)

lemma has_bottom (ap : Apart a b c d) :
    clash a b c d ↔ a.val < 2 ∨ b.val < 2 ∨ c.val < 2 ∨ d.val < 2 := by
  constructor
  · intro e
    by_contra! h
    exact no_clash h.1 h.2.1 h.2.2.1 h.2.2.2 e
  rintro (ha | hb | hc | hd)
  · exact bottom_first ap ha
  · exact clash_flip.mpr (bottom_first (by grind [Apart]) hb)
  · exact clash_move.mpr (clash_flip.mpr (bottom_first (by grind [Apart]) hc))
  · exact clash_reverse.mpr (clash_move.mpr (clash_flip.mpr (bottom_first (by grind [Apart]) hd)))

end LocalSelect
end WernQuartets
