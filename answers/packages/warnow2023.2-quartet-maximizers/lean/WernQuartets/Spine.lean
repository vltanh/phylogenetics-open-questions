module
public import WernQuartets.Anchors
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset
open scoped Classical
namespace LocalRanks

variable {n : ℕ} (h : 6 ≤ n)

def lo : Fin n := ⟨2,by omega⟩
def hi : Fin n := ⟨n-1,by omega⟩
def botA : Fin n := ⟨0,by omega⟩
def botB : Fin n := ⟨1,by omega⟩

def inside (x : Fin n) : Prop := 2 < x.val ∧ x.val < n-1

lemma inner {x y : Fin n} (hx : inside x) (hy : y.val < 2) :
    Apart (lo h) x y (hi h) := by
  simp only [Apart, lo, hi, ne_eq, Fin.ext_iff]
  unfold inside at hx
  omega

lemma bot_apart : Apart (lo h) (botA h) (botB h) (hi h) := by
  simp only [Apart, lo, hi, botA, botB, ne_eq, Fin.ext_iff]
  omega

lemma least_rank (p : Placement n) (x : Fin n) (hx : x ≠ lo h) : rank p (lo h) < rank p x := by
  have := p.left_pos
  have := p.left_le_right
  simp only [lo, ne_eq, Fin.ext_iff] at *
  unfold rank
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]
  split_ifs <;> omega

lemma most_rank (p : Placement n) (x : Fin n) (hx : x ≠ hi h) : rank p x < rank p (hi h) := by
  have := p.right_lt
  have := p.left_le_right
  simp only [hi, ne_eq, Fin.ext_iff] at *
  unfold rank
  simp only [show n-1 ≠ 0 by omega, show n-1 ≠ 1 by omega, ite_false]
  split_ifs <;> omega

lemma gap_test (p : Placement n) {x i : Fin n} (hx : x.val < 2) (hi' : inside i) :
    resolve (placementProfile p) (lo h) x i (hi h) ↔
      (if x.val = 0 then p.leftGap else p.rightGap) < i.val-1 := by
  have ap := inner h hi' hx
  have l := least_rank h p x (by grind [Apart])
  have li := least_rank h p i (by grind [Apart])
  have u := most_rank h p i (by grind [Apart])
  rw [resolve_shape p (by grind [Apart])]
  have eq : shape (rank p) (lo h) x i (hi h) ↔ rank p x < rank p i := by
    simp only [shape, max_lt_iff, lt_min_iff]
    omega
  rw [eq]
  unfold inside at hi'
  unfold rank
  split_ifs <;> omega

lemma cherry_test (p : Placement n) :
    resolve (placementProfile p) (lo h) (hi h) (botA h) (botB h) ↔ p.cherry = true := by
  have ap := bot_apart h
  have hl := least_rank h p (botA h) (by grind [Apart])
  have hu := most_rank h p (botA h) (by grind [Apart])
  rw [resolve_shape p (by grind [Apart])]
  have eq : shape (rank p) (lo h) (hi h) (botA h) (botB h) ↔
      rank p (botA h) = rank p (botB h) := by
    simp only [shape, max_lt_iff, lt_min_iff]
    omega
  rw [eq, tied p (by grind [Apart])]
  simp [botA, botB]

private def across (r : Fin n → ℕ) (a b c d : Fin n) : Prop :=
  max (r a) (r b) < min (r c) (r d) ∨ max (r c) (r d) < min (r a) (r b)

variable {Q : Profile n} (sub : Q ⊆ cycleSupport n)
include sub

private lemma crossed {a b c d : Fin n} (e : resolve Q a b c d) :
    (across geneticRank a b c d ∨ across leftRank a b c d) ∨ across rightRank a b c d := by
  obtain ⟨q,hq,rfl,rfl,rfl,rfl⟩ := e
  exact sub hq

lemma comparable_order {x y : Fin n} (ap : Apart (lo h) x y (hi h))
    (e : resolve Q (lo h) x y (hi h)) (both : x.val < 2 ∧ y.val < 2 ∨ 2 ≤ x.val ∧ 2 ≤ y.val) :
    x.val < y.val := by
  have he := crossed sub e
  simp only [Apart, lo, hi, ne_eq, Fin.ext_iff] at ap
  unfold across lo hi at he
  rcases he with (he | he) | he
  · unfold geneticRank at he
    simp only [max_lt_iff, lt_min_iff] at he
    split_ifs at he <;> omega
  · simp only [leftRank, max_lt_iff, lt_min_iff] at he
    omega
  · unfold rightRank at he
    simp only [max_lt_iff, lt_min_iff] at he
    split_ifs at he <;> omega

lemma equal_bottom {x y : Fin n}
    (e : resolve Q (lo h) (hi h) x y) : x.val < 2 ∧ y.val < 2 := by
  have he := crossed sub e
  unfold across lo hi at he
  rcases he with (he | he) | he
  · unfold geneticRank at he
    simp only [max_lt_iff, lt_min_iff] at he
    split_ifs at he <;> omega
  · simp only [leftRank, max_lt_iff, lt_min_iff] at he
    omega
  · unfold rightRank at he
    simp only [max_lt_iff, lt_min_iff] at he
    split_ifs at he <;> omega

variable (co : Coherent (resolve Q))
include co

lemma ordinary {x y : Fin n} (hx : inside x) (hy : inside y) (lt : x.val < y.val) :
    resolve Q (lo h) x y (hi h) := by
  have ap : Apart (lo h) x y (hi h) := by
    unfold inside at *
    simp only [Apart, lo, hi, ne_eq, Fin.ext_iff]
    omega
  unfold inside at hx hy
  rcases co.total ap with e | e | e
  · exact e
  · have := comparable_order h sub (by grind [Apart]) e (by omega)
    omega
  · have := equal_bottom h sub e
    omega

lemma mixed {x i : Fin n} (hx : x.val < 2) (hi' : inside i) :
    resolve Q (lo h) i x (hi h) ∨ resolve Q (lo h) x i (hi h) := by
  have ap := inner h hi' hx
  rcases co.total ap with e | e | e
  · exact .inl e
  · exact .inr e
  · have := equal_bottom h sub e
    unfold inside at hi'
    omega

lemma bottoms :
    resolve Q (lo h) (botA h) (botB h) (hi h) ∨
    resolve Q (lo h) (hi h) (botA h) (botB h) := by
  have ap := bot_apart h
  rcases co.total ap with e | e | e
  · exact .inl e
  · have := comparable_order h sub (by grind [Apart]) e (by simp only [botA, botB, Fin.val_mk]; omega)
    simp only [botA, botB, Fin.val_mk] at this
    omega
  · exact .inr e

end LocalRanks
end WernQuartets
