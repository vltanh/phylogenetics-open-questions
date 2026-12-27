module
public import MaskSTAR.Recovery
public section

namespace MaskSTARChallenge
open MaskSTAR Finset
open scoped Classical
variable {α : Type} [DecidableEq α]

theorem cancel (S : Finset α) (f : Finset α → ℝ) (a : α) (ha : a ∈ S)
    (invariant : ∀ B, f (insert a B) = f B) : alt S f = 0 :=
  MaskSTAR.cancel S f a ha invariant

theorem targetAlt (S : Finset α) (hs : S.Nonempty) (c : ℝ) :
    alt S (target c) = -c :=
  MaskSTAR.targetAlt S hs c

theorem hidden (S M : Finset α) (f : Finset α → ℝ) (h : ¬ S ⊆ M) :
    alt S (fun B => f (B ∩ M)) = 0 :=
  MaskSTAR.hidden S M f h

theorem maskAlt (U S : Finset α) (P : Finset α → ℝ) (w : Finset α → Finset α → ℝ) :
    alt S (response U P w) =
      ∑ M ∈ U.powerset, if S ⊆ M then P M * alt S (w M) else 0 :=
  MaskSTAR.maskAlt U S P w

theorem complete (U : Finset α) (hu : U.Nonempty) (P : Finset α → ℝ)
    (w : Finset α → Finset α → ℝ) (c : ℝ)
    (eq : ∀ B ⊆ U, response U P w B = target c B) :
    P U * alt U (w U) = -c :=
  MaskSTAR.complete U hu P w c eq

theorem positive (U S : Finset α) (P : Finset α → ℝ)
    (nn : ∀ M ⊆ U, 0 ≤ P M) (full : 0 < P U) (sub : S ⊆ U) :
    0 < inc U P S :=
  MaskSTAR.positive U S P nn full sub

theorem sumVisible (U B : Finset α) (P f : Finset α → ℝ) :
    response U P (fun _ R => ∑ S ∈ R.powerset, f S) B =
      ∑ S ∈ B.powerset, inc U P S * f S :=
  MaskSTAR.sumVisible U B P f

theorem inversion (B : Finset α) :
    (∑ S ∈ B.powerset, if S = ∅ then 0 else -(-1:ℝ)^S.card) = target 1 B :=
  MaskSTAR.inversion B

theorem unbiased (U : Finset α) (P : Finset α → ℝ)
    (nn : ∀ M ⊆ U, 0 ≤ P M) (full : 0 < P U) (B : Finset α) (sub : B ⊆ U) :
    response U P (fun _ => corrected U P) B = target 1 B :=
  MaskSTAR.unbiased U P nn full B sub

theorem fullIff (U : Finset α) (hu : U.Nonempty) (P : Finset α → ℝ)
    (nn : ∀ M ⊆ U, 0 ≤ P M) :
    (∃ w, ∀ B ⊆ U, response U P w B = target 1 B) ↔ 0 < P U :=
  MaskSTAR.fullIff U hu P nn

theorem uniqueness (U : Finset α) (P : Finset α → ℝ)
    (nn : ∀ M ⊆ U, 0 ≤ P M) (full : 0 < P U) (w : Finset α → ℝ)
    (eq : ∀ B ⊆ U, response U P (fun _ => w) B = target 1 B)
    (B : Finset α) (sub : B ⊆ U) : w B = corrected U P B :=
  MaskSTAR.uniqueness U P nn full w eq B sub

theorem strictGrowth (U B M : Finset α) (i : α) (P : Finset α → ℝ)
    (nn : ∀ R ⊆ U, 0 ≤ P R) (sub : M ⊆ U) (pos : 0 < P M)
    (bi : i ∈ B) (mi : i ∉ M) (hit : (B ∩ M).Nonempty) :
    response U P raw {i} < response U P raw B :=
  MaskSTAR.strictGrowth U B M i P nn sub pos bi mi hit

theorem onlyExtremes (U B : Finset α) (P : Finset α → ℝ)
    (h : ∀ M ⊆ U, M ≠ ∅ → M ≠ U → P M = 0) (sub : B ⊆ U) :
    response U P raw B = target (P U) B :=
  MaskSTAR.onlyExtremes U B P h sub

theorem missingWitness (U M : Finset α) (three : 3 ≤ U.card)
    (non : M.Nonempty) (proper : M ⊂ U) :
    ∃ B ⊆ U, B.card = U.card-1 ∧ ∃ i ∈ B, i ∉ M ∧ (B ∩ M).Nonempty :=
  MaskSTAR.missingWitness U M three non proper

theorem nonflat (U M : Finset α) (P : Finset α → ℝ)
    (three : 3 ≤ U.card) (non : M.Nonempty) (proper : M ⊂ U)
    (nn : ∀ R ⊆ U, 0 ≤ P R) (pos : 0 < P M)
    (g : ℕ → ℝ) (symm : ∀ B ⊆ U, response U P raw B = g B.card) :
    g 1 < g (U.card-1) :=
  MaskSTAR.nonflat U M P three non proper nn pos g symm

theorem burden (U : Finset α) (hu : U.Nonempty) (P : Finset α → ℝ)
    (w : Finset α → Finset α → ℝ) (z : w U ∅ = 0) (pos : 0 < P U)
    (eq : ∀ B ⊆ U, response U P w B = target 1 B)
    (L : ℝ) (bd : ∀ B ⊆ U, B ≠ ∅ → |w U B| ≤ L) :
    1 ≤ P U * ((2^(U.card) - 1 : ℝ) * L) :=
  MaskSTAR.burden U hu P w z pos eq L bd

theorem budgetSharp (U : Finset α) (t : ℝ)
    (w : Finset α → ℝ) (zero : w ∅ = 0)
    (rest : ∀ B ⊆ U, B ≠ ∅ → w B = -(-1:ℝ)^B.card*t) :
    alt U w = -(2^U.card-1)*t :=
  MaskSTAR.budgetSharp U t w zero rest

theorem inject (U : Finset α) (f g : Finset α → ℝ)
    (h : ∀ S ⊆ U, alt S f = alt S g) (B : Finset α) (sub : B ⊆ U) :
    f B = g B :=
  MaskSTAR.inject U f g h B sub

theorem fit (U : Finset α) (P : Finset α → ℝ) (w : Finset α → Finset α → ℝ)
    (t : ℝ) (scale : P U * (2^U.card-1) * t = 1)
    (empty : ∀ M ⊆ U, w M ∅ = 0)
    (whole : ∀ B ⊆ U, B ≠ ∅ → w U B = -(-1:ℝ)^B.card*t)
    (off : ∀ M ⊂ U, ∀ R ⊂ M, w M R = 0)
    (diag : ∀ M ⊂ U, M ≠ ∅ →
      P M * ((-1:ℝ)^M.card * w M M) = -1 + P U * (2^M.card-1) * t)
    (B : Finset α) (sub : B ⊆ U) : response U P w B = target 1 B :=
  MaskSTAR.fit U P w t scale empty whole off diag B sub

omit [DecidableEq α] in
theorem clade (U C : Finset α) (sub : C ⊆ U) (T : α → ℝ)
    (inside : ∀ k ∈ C, T k < 1/3)
    (outside : ∀ k ∈ U, k ∉ C → 1/3 < T k) :
    2 + (U.filter (fun k => T k < 1/3)).card = 2 + C.card :=
  MaskSTAR.clade U C sub T inside outside

theorem sideGap (x y z a u e : ℝ) (lt : 6*e < y-x)
    (ha : |a+(z+y/3)| ≤ e) (hu : |u+(z+x/3)| ≤ e) : a < u :=
  MaskSTAR.sideGap x y z a u e lt ha hu

theorem unrootedGap (x y a o u v e : ℝ) (lt : 12*e < y-x) (pos : 0 ≤ x)
    (ha : |a+(x+y/3)| ≤ e) (hu : |u+(x+x/3)| ≤ e)
    (ho : |o| ≤ e) (hv : |v| ≤ e) :
    0 < pairGap a o u v ∧ a < u ∧ a < o :=
  MaskSTAR.unrootedGap x y a o u v e lt pos ha hu ho hv

theorem mergeGap (a o u v r s d : ℝ)
    (h : 0 < pairGap a o u v) (k : 0 < pairGap a o r s) :
    0 < pairGap a o ((u+r-d)/2) ((v+s-d)/2) :=
  MaskSTAR.mergeGap a o u v r s d h k

theorem weighted (a u v t : ℝ) (l : a < u) (r : a < v) (lo : 0 ≤ t) (hi : t ≤ 1) :
    a < t*u+(1-t)*v :=
  MaskSTAR.weighted a u v t l r lo hi

theorem threshold (t : ℝ) (pos : 0 < t) :
    Real.exp (-t)/3 < 1/3 ∧ 1/3 < 1-2*Real.exp (-t)/3 :=
  MaskSTAR.threshold t pos

end MaskSTARChallenge
