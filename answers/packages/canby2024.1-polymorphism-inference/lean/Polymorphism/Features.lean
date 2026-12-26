module
public import Polymorphism.Quadratic
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {I : Type} [Fintype I]

lemma geometricPos (F : I → Finset ℕ) (s : I → ℝ) (hs : ∀ x, 0 < s x)
    (le : ∀ x, ((F x).card : ℝ) ≤ s x) :
    Positive (fun x y => ((F x ∩ F y).card : ℝ) /
      (s x + s y - ((F x ∩ F y).card : ℝ))) := by
  let R := fun x y => ((F x ∩ F y).card : ℝ) / (s x + s y)
  have pw (n : ℕ) : Positive (fun x y => R x y ^ n) := by
    induction n with
    | zero => simp only [pow_zero]; exact onePos
    | succ n ih =>
      have eq : (fun x y => R x y ^ (n+1)) =
          (fun x y => ((F x ∩ F y).card : ℝ) * R x y ^ n / (s x + s y)) := by
        funext x y
        rw [pow_succ',mul_div_right_comm]
      rw [eq]
      exact dividePos (featurePos ih F) s hs
  apply limitPos (fun n x y => ∑ j ∈ range n, R x y ^ (j+1))
  · intro n
    exact sumPos _ _ (fun i => pw (i+1))
  intro x y
  have ax := hs x
  have ay := hs y
  have bound : ((F x ∩ F y).card : ℝ) ≤ s x :=
    le_trans (by exact_mod_cast (card_le_card (inter_subset_left (s₁ := F x) (s₂ := F y)))) (le x)
  have non : 0 ≤ R x y := by unfold R; positivity
  have lt : R x y < 1 := (div_lt_one (by positivity : 0 < s x + s y)).mpr (by linarith)
  have geo := (hasSum_geometric_of_lt_one non lt).mul_right (R x y)
  have result : (1 - R x y)⁻¹ * R x y = ((F x ∩ F y).card : ℝ) /
      (s x + s y - ((F x ∩ F y).card : ℝ)) := by
    have pos : 0 < s x + s y - ((F x ∩ F y).card : ℝ) := by linarith
    unfold R
    rw [one_sub_div (by positivity)]
    field_simp
  rw [result] at geo
  simpa only [pow_succ] using geo.tendsto_sum_nat

lemma equalPos (F : I → Finset ℕ) (s : I → ℕ) (le : ∀ x, (F x).card ≤ s x) :
    Positive (fun x y => if (F x ∩ F y).card = s x ∧ (F x ∩ F y).card = s y
      then (1:ℝ) else 0) := by
  let T (x : I) : Finset (Finset ℕ) := if (F x).card = s x then {F x} else ∅
  have eq (x y : I) :
      (if (F x ∩ F y).card = s x ∧ (F x ∩ F y).card = s y then (1:ℝ) else 0) =
      ((T x ∩ T y).card : ℝ) * 1 := by
    have a : (F x ∩ F y).card ≤ (F x).card := card_le_card inter_subset_left
    have b : (F x ∩ F y).card ≤ (F y).card := card_le_card inter_subset_right
    have ax := le x
    have ay := le y
    split_ifs with h
    · have e : F x = F y :=
        (eq_of_subset_of_card_le inter_subset_left (ax.trans h.1.ge)).symm.trans
          (eq_of_subset_of_card_le inter_subset_right (ay.trans h.2.ge))
      have xf : (F x).card = s x := by omega
      have yf : (F y).card = s y := by omega
      unfold T
      rw [ite_eq_left xf,ite_eq_left yf,e]
      simp
    by_cases xf : (F x).card = s x
    · by_cases yf : (F y).card = s y
      · have ne : F x ≠ F y := by
          intro he
          apply h
          rw [he] at xf ⊢
          rw [inter_self]
          exact ⟨xf,yf⟩
        simp [T,xf,yf,ne]
      simp [T,yf]
    simp [T,xf]
  simp_rw [eq]
  exact featurePos onePos T

lemma byCountPos (kind : Similarity) (F : I → Finset ℕ) (s : I → ℕ)
    (le : ∀ x, (F x).card ≤ s x) :
    Positive (fun x y => byCount kind (s x) (s y) (F x ∩ F y).card) := by
  cases kind with
  | exactMatch => exact equalPos F s le
  | independentDraw =>
    have h := scalePos (featurePos onePos F) (fun x => (s x : ℝ)⁻¹)
    have e (x y : I) :
        byCount .independentDraw (s x) (s y) (F x ∩ F y).card =
          (s x : ℝ)⁻¹ * (s y : ℝ)⁻¹ * (((F x ∩ F y).card : ℝ) * 1) := by
      simp only [byCount, div_eq_mul_inv, mul_inv]
      ring
    simp_rw [e]
    exact h
  | jaccard =>
    let d := fun x => max (s x : ℝ) 1
    have bound (x : I) : ((F x).card : ℝ) ≤ d x :=
      le_trans (by exact_mod_cast le x) (le_max_left _ _)
    have eq (x y : I) : byCount .jaccard (s x) (s y) (F x ∩ F y).card =
        ((F x ∩ F y).card : ℝ) / (d x + d y - ((F x ∩ F y).card : ℝ)) := by
      have a : (F x ∩ F y).card ≤ s x := (card_le_card inter_subset_left).trans (le x)
      have b : (F x ∩ F y).card ≤ s y := (card_le_card inter_subset_right).trans (le y)
      by_cases h : (F x ∩ F y).card = 0
      · simp [h,byCount]
      have ax : (1:ℝ) ≤ s x := by exact_mod_cast (show 1 ≤ s x by omega)
      have ay : (1:ℝ) ≤ s y := by exact_mod_cast (show 1 ≤ s y by omega)
      simp [d,max_eq_left ax,max_eq_left ay,byCount]
    simp_rw [eq]
    exact geometricPos F d (fun _ => lt_of_lt_of_le zero_lt_one (le_max_right _ _)) bound

def seen {B : ℕ} (k : ℕ) (x : State B) : Finset ℕ :=
  match x with
  | .inl (A,_) => shared k A
  | _ => ∅

def weight {B : ℕ} (x : State B) : ℕ :=
  match x with
  | .inl (A,_) => A.card
  | _ => 1

lemma maskPos {B : ℕ} (kind : Similarity) (k : ℕ) :
    Positive (masked (B := B) kind k) := by
  have bound (x : State B) : (seen k x).card ≤ weight x := by
    rcases x with ⟨A,n⟩|x
    · exact sharedSmall k A
    simp [seen,weight]
  have eq : masked (B := B) kind k = fun x y =>
      byCount kind (weight x) (weight y) (seen k x ∩ seen k y).card := by
    funext x y
    rcases x with ⟨A,n⟩|x <;> rcases y with ⟨D,d⟩|y <;>
      first | rfl | cases kind <;> simp [masked,byCount,seen,weight]
  rw [eq]
  exact byCountPos kind (seen k) weight bound

end Polymorphism
