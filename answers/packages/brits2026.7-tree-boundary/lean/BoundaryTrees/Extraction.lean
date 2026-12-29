module

public import BoundaryTrees.Atom

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}

lemma split_pos (U : Signal X) (s : Finset X) : positiveNormalized (splitSpectrum U s) := by
  exact ⟨by rw [splitSpectrum,restore_zero,Real.exp_zero],fun _ => Real.exp_pos _⟩

lemma split_eq (U V : Signal X) (s : Finset X) :
    splitSpectrum U s = splitSpectrum V s ↔ ∀ d ≠ 0, index U (atom s d) = index V (atom s d) := by
  unfold splitSpectrum
  rw [← restore_eq]
  simp only [funext_iff,Real.exp_eq_exp]

lemma index_ext_atom (u : healthy U) (ha : trimmed S a) (es : s.Nonempty) (hd : d ≠ 0) :
    index (extend U S a) (atom s d) =
    index U (atom s d) + coefficient (fun h => Real.log (a s h)) d := by
  rw [index_extend u S (fun s _ => ha.2.2 s)]
  simp only [index_atom es hd,sum_ite_eq]
  by_cases k : s ∈ S
  · simp [k]
  simp [k,ha.2.1 _ k,coefficient,identity]

lemma index_ext_outside (u : healthy U) (ha : trimmed S a) (z : outside S r) :
    index (extend U S a) r = index U r := by
  rw [index_extend u S (fun s _ => ha.2.2 s),sum_eq_zero,add_zero]
  exact fun s hs => index_outside _ _ (z s hs)

/-- `lem:extract` An independent split channel multiplies its own extracted spectrum. -/
theorem Proof.extract {X : Type} [Fintype X] [DecidableEq X] (U : Signal X)
    (u : healthy U) (S : Finset (Finset X)) (a : Finset X → Spectrum) (ha : trimmed S a)
    (s : Finset X) (es : s.Nonempty) (h : Character) :
    splitSpectrum (extend U S a) s h = splitSpectrum U s h * a s h := by
  have eq := (restore_eq (v := fun d => index (extend U S a) (atom s d))
    (w := fun d => index U (atom s d) + coefficient (fun h => Real.log (a s h)) d)).mpr
    (fun _ hd => index_ext_atom u ha es hd)
  rw [splitSpectrum,eq,restore_add,restore_coeff,(ha.2.2 s).1,Real.log_one,sub_zero,
    Real.exp_add,Real.exp_log ((ha.2.2 s).2 h)]
  rfl

/-- `thm:contrast` Equality after free split factors separates into core contrasts and
independent split ratios. -/
theorem Proof.contrast {X : Type} [Fintype X] [DecidableEq X] (U V : Signal X)
    (u : healthy U) (v : healthy V) (S T : Finset (Finset X)) (a b : Finset X → Spectrum)
    (ha : trimmed S a) (hb : trimmed T b) :
    extend U S a = extend V T b ↔ agrees (S ∪ T) U V ∧
    ∀ s ∈ S ∪ T, ∀ h, a s h = correction U V s h * b s h := by
  have proper (s) (hs : s ∈ S ∪ T) : s.Nonempty :=
    (mem_union.mp hs).elim (ha.1 _ ) (hb.1 _)
  have outside_eq (r) (z : outside (S ∪ T) r) :
      index (extend U S a) r = index (extend V T b) r ↔ index U r = index V r := by
    rw [index_ext_outside u ha (fun s h => z s (mem_union_left _ h)),
      index_ext_outside v hb (fun s h => z s (mem_union_right _ h))]
  have split (s) (hs : s ∈ S ∪ T) :
      splitSpectrum (extend U S a) s = splitSpectrum (extend V T b) s ↔
      ∀ h, a s h = correction U V s h * b s h := by
    rw [funext_iff]
    refine forall_congr' fun h => ?_
    rw [Proof.extract _ u _ _ ha _ (proper _ hs),Proof.extract _ v _ _ hb _ (proper _ hs),
      correction,div_mul_eq_mul_div,eq_div_iff (split_pos U s |>.2 h).ne',mul_comm (a s h)]
  constructor
  · intro eq
    exact ⟨fun r _ z => (outside_eq r z).mp (by rw [eq]),
      fun s hs => (split s hs).mp (by rw [eq])⟩
  rintro ⟨z,j⟩
  apply (Proof.signal _ _ (u.extend S (fun s _ => ha.2.2 s))
    (v.extend T (fun s _ => hb.2.2 s))).mpr
  intro r ne
  by_cases c : outside (S ∪ T) r
  · exact (outside_eq r c).mpr (z r ne c)
  unfold outside at c
  push Not at c
  obtain ⟨s,hs,d,rfl⟩ := c
  exact (split_eq _ _ _).mp ((split _ hs).mpr (j s hs)) d
    (fun e => ne (by rw [e,atom_zero]))

end
end BoundaryTrees
