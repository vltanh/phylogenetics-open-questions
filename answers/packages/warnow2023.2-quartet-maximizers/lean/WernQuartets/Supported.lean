module
public import WernQuartets.LeafRanks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset
open scoped Classical
namespace LocalRanks

lemma coherent_placement {n : ℕ} (p : Placement n) :
    Coherent (resolve (placementProfile p)) := by
  constructor
  · intro a b c d h e
    rw [resolve_shape p h] at e
    rw [resolve_shape p (by grind [Apart])]
    unfold shape at *
    omega
  · intro a b c d h e
    rw [resolve_shape p h] at e
    rw [resolve_shape p (by grind [Apart])]
    unfold shape at *
    tauto
  · intro a b c d h e f
    rw [resolve_shape p h] at e
    rw [resolve_shape p (by grind [Apart])] at f
    obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
    rcases e with e | e | e | e <;> rcases f with f | f | f | f
    all_goals try omega
    · exact no_triple p ab ac bc e f
    · exact no_triple p ab ad bd e (e.trans f)
    · exact no_triple p ac ad cd f (f.trans e)
    · exact no_triple p bc bd cd (f.trans e.symm) f
  · intro a b c d h
    rw [resolve_shape p h, resolve_shape p (by grind [Apart]), resolve_shape p (by grind [Apart])]
    unfold shape
    omega
  · intro a b c d x h xa xb xc xd e
    rw [resolve_shape p h] at e
    rw [resolve_shape p (by grind [Apart]), resolve_shape p (by grind [Apart])]
    unfold shape at *
    omega

private lemma ordinary_right {n : ℕ} {p : Placement n} {x y : Fin n}
    (lt : rank p x < rank p y) (hx : 2 ≤ x.val) : rightRank x < rightRank y := by
  by_cases hy : 2 ≤ y.val
  · have ho := rank_order p lt (.inr ⟨hx,hy⟩)
    unfold rightRank
    split_ifs <;> omega
  · unfold rightRank
    split_ifs <;> omega

private lemma ordinary_left {n : ℕ} {p : Placement n} {x y : Fin n}
    (lt : rank p x < rank p y) (hy : 2 ≤ y.val) : leftRank x < leftRank y := by
  by_cases hx : 2 ≤ x.val
  · exact rank_order p lt (.inr ⟨hx,hy⟩)
  · unfold leftRank
    omega

private lemma genetic_lt {n : ℕ} {p : Placement n} {x y : Fin n}
    (lt : rank p x < rank p y) (hx : x.val ≠ 1) (hy : y.val ≠ 0) :
    geneticRank x < geneticRank y := by
  have ho := rank_order p lt
  unfold geneticRank
  split_ifs <;> omega

private def sep {n : ℕ} (a b c d : Fin n) : Prop :=
  max (geneticRank a) (geneticRank b) < min (geneticRank c) (geneticRank d) ∨
  max (leftRank a) (leftRank b) < min (leftRank c) (leftRank d) ∨
  max (rightRank a) (rightRank b) < min (rightRank c) (rightRank d)

private lemma ordered_sep {n : ℕ} {p : Placement n} {a b c d : Fin n}
    (h : max (rank p a) (rank p b) < min (rank p c) (rank p d)) : sep a b c d := by
  simp only [max_lt_iff, lt_min_iff] at h
  obtain ⟨⟨ac,bc⟩,ad,bd⟩ := h
  simp only [sep, max_lt_iff, lt_min_iff]
  by_cases hab : 2 ≤ a.val ∧ 2 ≤ b.val
  · exact .inr (.inr ⟨⟨ordinary_right ac hab.1,ordinary_right bc hab.2⟩,
       ordinary_right ad hab.1,ordinary_right bd hab.2⟩)
  by_cases hcd : 2 ≤ c.val ∧ 2 ≤ d.val
  · exact .inr (.inl ⟨⟨ordinary_left ac hcd.1,ordinary_left bc hcd.1⟩,
       ordinary_left ad hcd.2,ordinary_left bd hcd.2⟩)
  have := rank_order p ac
  have := rank_order p ad
  have := rank_order p bc
  have := rank_order p bd
  have ha : a.val ≠ 1 := by omega
  have hb : b.val ≠ 1 := by omega
  have hc : c.val ≠ 0 := by omega
  have hd : d.val ≠ 0 := by omega
  exact .inl ⟨⟨genetic_lt ac ha hc,genetic_lt bc hb hc⟩,
    genetic_lt ad ha hd,genetic_lt bd hb hd⟩

private lemma tied_sep {n : ℕ} {p : Placement n} {a b c d : Fin n}
    (h : Apart a b c d) (e : rank p a = rank p b) : sep a b c d := by
  have := (tied p h.1).mp e
  right
  left
  unfold leftRank
  unfold Apart at h
  omega

lemma support_placement {n : ℕ} (p : Placement n) : placementProfile p ⊆ cycleSupport n := by
  intro q hq
  have h := apart_quartet q
  have se : sep (q 0) (q 1) (q 2) (q 3) ∨ sep (q 2) (q 3) (q 0) (q 1) := by
    rcases (mem_shape p q).mp hq with he | he | he | he
    · exact .inl (tied_sep h he)
    · exact .inr (tied_sep (by grind [Apart]) he)
    · exact .inl (ordered_sep he)
    · exact .inr (ordered_sep he)
  simp only [cycleSupport, Set.mem_union, caterpillar, Set.mem_ofPred_eq]
  unfold sep at se
  tauto

end LocalRanks
end WernQuartets
