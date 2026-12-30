module

public import BoundaryTrees.Defs

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {f A B L R Z : Spectrum} {s j k t : Character}

@[simp] lemma twice (x : Character) : x + x = 0 := by
  revert x
  decide

lemma nz_chars : ∀ t : Character, t ≠ 0 → ∃ j k : Character, j ≠ 0 ∧ k ≠ 0 ∧
     t ≠ j ∧ t ≠ k ∧ j ≠ k := by decide

lemma sum_chars : ∀ s j k : Character, s ≠ 0 → j ≠ 0 → k ≠ 0 → s ≠ j → s ≠ k → j ≠ k →
    s + j + k = 0 := by decide

lemma char_cases : ∀ s j k x : Character, s ≠ 0 → j ≠ 0 → k ≠ 0 → s ≠ j → s ≠ k → j ≠ k →
    x ≠ 0 → x = s ∨ x = j ∨ x = k := by
  intro a b c y ha hb hc u v w h
  by_cases f : y = a
  · exact .inl f
  by_cases g : y = b
  · exact .inr (.inl g)
  exact .inr (.inr (add_left_cancel ((sum_chars a b y ha hb h u (Ne.symm f) (Ne.symm g)).trans
    (sum_chars a b c ha hb hc u v w).symm)))

lemma char_distinct : ∀ s j k : Character, s ≠ 0 → j ≠ 0 → k ≠ 0 → s + j + k = 0 →
    s ≠ j ∧ s ≠ k ∧ j ≠ k := by decide

lemma char_solve : ∀ s j : Character, s + j = 0 → s = j := by decide

lemma char_ne : (1 : Character) ≠ 0 := by decide

structure Base (f A B : Spectrum) : Prop where
  ref : positiveNormalized f
  bound : unitBounded f
  posA (x : Character) : 0 < A x
  posB (x : Character) : 0 < B x
  share : A 0 + B 0 = 1

structure Pairs (f A B L R Z : Spectrum) : Prop where
  left : positiveNormalized L
  right : positiveNormalized R
  tip : positiveNormalized Z
  lr (h) : L h * R h = f h
  lz (h) : L h * Z h = leftPair f A B h
  rz (h) : R h * Z h = rightPair f A B h

lemma Base.lp (b : Base f A B) (h : Character) : 0 < leftPair f A B h :=
  add_pos (b.posA _) (mul_pos (b.posB _) (b.ref.2 _))

lemma Base.rp (b : Base f A B) (h : Character) : 0 < rightPair f A B h :=
  add_pos (mul_pos (b.posA _) (b.ref.2 _)) (b.posB _)

lemma starMatch.pairs (a : starMatch f A B L R Z) (b : Base f A B) :
    Pairs f A B L R Z := by
  refine ⟨a.1,a.2.1,a.2.2.1,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have w := a.2.2.2 h h 0 (by simp)
    simpa only [threePort,a.2.2.1.1,mul_one,← add_mul,b.share,one_mul] using w.symm
  · have w := a.2.2.2 h 0 h (by simp)
    simpa only [threePort,a.2.1.1,mul_one,b.ref.1,leftPair] using w.symm
  have w := a.2.2.2 0 h h (by simp)
  simpa only [threePort,a.1.1,one_mul,mul_one,b.ref.1,rightPair] using w.symm

lemma Pairs.unique (a : Pairs f A B L R Z) :
    L = leftConnector f A B ∧ R = rightConnector f A B ∧ Z = hybridConnector f A B := by
  refine ⟨funext fun h => ?_,funext fun h => ?_,funext fun h => ?_⟩
  all_goals
    have l := a.left.2 h
    have r := a.right.2 h
    have z := a.tip.2 h
    simp only [leftConnector,rightConnector,hybridConnector,← a.lr,← a.lz,← a.rz]
  · rw [show L h * R h * (L h * Z h) / (R h * Z h) = L h ^2 by field_simp, Real.sqrt_sq l.le]
  · rw [show L h * R h * (R h * Z h) / (L h * Z h) = R h ^2 by field_simp, Real.sqrt_sq r.le]
  rw [show L h * Z h * (R h * Z h) / (L h * R h) = Z h ^2 by field_simp, Real.sqrt_sq z.le]

end
end BoundaryTrees
