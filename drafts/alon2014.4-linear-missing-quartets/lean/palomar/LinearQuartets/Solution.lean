module
public import LinearQuartets.Algorithm
public import LinearQuartets.Counterexample
public import LinearQuartets.Design
public import LinearQuartets.WitnessAlgorithm
public import LinearQuartets.WitnessExamples

@[expose] public section
namespace LinearQuartetsChallenge
open LinearQuartets
open Finset
set_option autoImplicit false

theorem certificate_sound {k m : ℕ} (R : Fin m → Fin k → Fin 3)
    (D : Finset (Fin k)) (C : Finset (Finset (Fin k)))
    (q : Fin k → Fin 3) (hlocal : LocalFits R C q)
    (cert : Certificate k m) (p : Fin k → Option (Fin 3))
    (hp : contextMatches q p) (hc : checkCertificate R D C p cert = true) :
    Fits R D q := by
  exact LinearQuartets.certificate_sound R D C q hlocal cert p hp hc

theorem local_five_exists (P : PartialSystem 5) (hP : ThreeCompatible P)
    (hu : ∀ a b, P a = none → P b = none → a = b) :
    ∃ Q : System 5, TreeLike Q ∧ Extends Q P := by
  exact LinearQuartets.local_five_exists P hP hu

theorem local_five_unique (P : PartialSystem 5)
    (hu : ∀ a b, P a = none → P b = none → a = b)
    (Q R : System 5) (hQ : TreeLike Q) (hR : TreeLike R)
    (heQ : Extends Q P) (heR : Extends R P) : Q = R := by
  exact LinearQuartets.local_five_unique P hu Q R hQ hR heQ heR

theorem local_six_exists (P : PartialSystem 6) (hP : ThreeCompatible P)
    (hu : ∀ a b, P a = none → P b = none → a = b)
    (hm : ∃ a, P a = none) :
    ∃ Q : System 6, TreeLike Q ∧ Extends Q P := by
  exact LinearQuartets.local_six_exists P hP hu hm

theorem holes_unique_in_scope {k n : ℕ} (P : PartialSystem n) (hP : LinearHoles P)
    (e : Scope k n) (hk : k ≤ 6) (a b : Cell n)
    (ha : taxa a ⊆ taxa e) (hb : taxa b ⊆ taxa e)
    (hpa : P a = none) (hpb : P b = none) : a = b := by
  exact LinearQuartets.holes_unique_in_scope P hP e hk a b ha hb hpa hpb

theorem five_patches_coherent {n : ℕ} (hn : 6 ≤ n) (P : PartialSystem n)
    (hP : LinearHoles P) (hl : LocalThree P)
    (a b : Scope 5 n) (A B : System 5)
    (hA : TreeLike A ∧ Extends A (partialPull P a))
    (hB : TreeLike B ∧ Extends B (partialPull P b))
    (ca cb : Cell 5) (he : ca.trans a = cb.trans b) : A ca = B cb := by
  exact LinearQuartets.five_patches_coherent hn P hP hl a b A B hA hB ca cb he

theorem linear_completion_iff_local_three {n : ℕ} (hn : 5 ≤ n)
    (P : PartialSystem n) (hP : LinearHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ LocalThree P := by
  exact LinearQuartets.linear_completion_iff_local_three hn P hP

theorem linear_completion_iff_three {n : ℕ} (hn : 5 ≤ n)
    (P : PartialSystem n) (hP : LinearHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ ThreeCompatible P := by
  exact LinearQuartets.linear_completion_iff_three hn P hP

theorem forced_fill_correct {n : ℕ} (P : PartialSystem n) (hP : LinearHoles P)
    (Q : System n) (hf : ForcedFill P Q) :
    (∃ R : System n, TreeLike R ∧ Extends R P) ↔ TreeLike Q := by
  exact LinearQuartets.forced_fill_correct P hP Q hf

theorem no_local_extension {k n : ℕ} (P : PartialSystem n) (e : Scope k n)
    (h : ¬ LocalExtension P e) : ¬ ∃ Q : System n, TreeLike Q ∧ Extends Q P := by
  exact LinearQuartets.no_local_extension P e h

theorem overlap_two_counterexample :
    ThreeCompatible counterPartial ∧
    (¬ ∃ Q : System 6, TreeLike Q ∧ Extends Q counterPartial) ∧
    (∀ c, counterPartial c = none ↔ c = cell6 0 ∨ c = cell6 5) ∧
    (taxa (cell6 0) ∩ taxa (cell6 5)).card = 2 := by
  exact LinearQuartets.overlap_two_counterexample

theorem quadratic_linear_design (m : ℕ) :
    (affineGround m).card = 7*m ∧ (affineHoles m).card = m*m ∧
    (∀ H ∈ affineHoles m, H.card = 4 ∧ H ⊆ affineGround m) ∧
    (∀ A ∈ affineHoles m, ∀ B ∈ affineHoles m, A ≠ B → (A ∩ B).card ≤ 1) := by
  exact LinearQuartets.quadratic_linear_design m

theorem local_six_anchor_exists (P : PartialSystem 6) (hP : ThreeCompatible P)
    (a : Fin 6) (ha : ∀ c, P c = none → a ∉ taxa c) :
    ∃ Q : System 6, TreeLike Q ∧ Extends Q P := by
  exact LinearQuartets.local_six_anchor_exists P hP a ha

theorem witness_chart_coherent {n : ℕ} (P : PartialSystem n) (hl : LocalThree P)
    (c : Cell n) (hp : P c = none) (x : Fin n) (hw : FreeWitness P c x)
    (e : Scope 5 n) (he : taxa e = insert x (taxa c))
    (f : Scope 5 n) (hf : CleanScope P f) (hcf : taxa c ⊆ taxa f)
    (A B : System 5) (hA : TreeLike A ∧ Extends A (partialPull P e))
    (hB : TreeLike B ∧ Extends B (partialPull P f))
    (ca cb : Cell 5) (hca : ca.trans e = c) (hcb : cb.trans f = c) :
    A ca = B cb := by
  exact LinearQuartets.witness_chart_coherent P hl c hp x hw e he f hf hcf A B hA hB ca cb hca hcb

theorem witness_completion_iff_local_three {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : WitnessHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ LocalThree P := by
  exact LinearQuartets.witness_completion_iff_local_three hn P hP

theorem witness_completion_iff_three {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : WitnessHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ ThreeCompatible P := by
  exact LinearQuartets.witness_completion_iff_three hn P hP

theorem clean_forced_fill_correct {n : ℕ} (P : PartialSystem n) (Q : System n)
    (hf : CleanForcedFill P Q) :
    (∃ R : System n, TreeLike R ∧ Extends R P) ↔ TreeLike Q := by
  exact LinearQuartets.clean_forced_fill_correct P Q hf

theorem linear_implies_witness {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : LinearHoles P) : WitnessHoles P := by
  exact LinearQuartets.linear_implies_witness hn P hP

theorem common_anchor_implies_witness {n : ℕ} (P : PartialSystem n)
    (x : Fin n) (hx : ∀ c, P c = none → x ∉ taxa c) : WitnessHoles P := by
  exact LinearQuartets.common_anchor_implies_witness P x hx

theorem witness_class_strict :
    WitnessHoles doubleBlockPartial ∧ ¬ LinearHoles doubleBlockPartial ∧
    (∀ x : Fin 10, ∃ c : Cell 10, doubleBlockPartial c = none ∧ x ∈ taxa c) := by
  exact LinearQuartets.witness_class_strict

end LinearQuartetsChallenge
