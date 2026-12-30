module
public import LCSThreshold.Local
public import LCSThreshold.Diagonal
public import LCSThreshold.Cube
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical

private lemma fold_avg_equiv {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (f : J → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [e.sum_comp, Fintype.card_congr e]

private lemma words_mgf {m n : ℕ} (f : Word m × Word n → ℝ)
    (lip : ∀ p p' : Word m × Word n, (oneBitApart p.1 p'.1 ∧ p.2 = p'.2) ∨
      (p.1 = p'.1 ∧ oneBitApart p.2 p'.2) → |f p - f p'| ≤ 1) (s : ℝ) :
    avg (fun p => Real.exp (s * (f p - avg f))) ≤ Real.cosh (s/2) ^ (m+n) := by
  let e := Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) Bool
  have step := cube_mgf (fun x => f (e x)) (by
    rintro x y ⟨i,h⟩
    apply lip
    cases i with
    | inl i =>
      exact Or.inl ⟨⟨i,fun j hj => h (.inl j) (by simp [hj])⟩,
        funext fun j => h (.inr j) (by simp)⟩
    | inr i =>
      exact Or.inr ⟨funext fun j => h (.inl j) (by simp),
        ⟨i,fun j hj => h (.inr j) (by simp [hj])⟩⟩) s
  rw [Subsingleton.elim (fun a b : Fin m ⊕ Fin n => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin m ⊕ Fin n))] at step
  rw [fold_avg_equiv e f, fold_avg_equiv e (fun p => Real.exp (s * (f p - avg f))),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at step
  exact step

theorem pair_mgf {n : ℕ} (f : WordPair n → ℝ)
    (lip : ∀ p p', neighbors p p' → |f p - f p'| ≤ 1) (s : ℝ) :
    avg (fun p => Real.exp (s * (f p - avg f))) ≤ Real.cosh (s/2) ^ (2*n) := by
  rw [two_mul]
  exact words_mgf f lip s

private lemma fold_average (n : ℕ) (g : ℕ → ℝ) :
    avg (fun p : WordPair (n+1) => g (lcs p.1 p.2)) =
    avg (fun p : Word n × Word (n+1) => g (lcs (Fin.cons false p.1) p.2)) := by
  let e : Bool × Word n × Word (n+1) ≃ WordPair (n+1) :=
    (Equiv.prodAssoc _ _ _).symm.trans
      ((Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prodCongr (Equiv.refl _))
  let c (k : ℕ) := (Equiv.refl (Fin k)).arrowCongr Equiv.boolNot
  let E := (c n).prodCongr (c (n+1))
  let F (b : Bool) (p : Word n × Word (n+1)) := g (lcs (Fin.cons b p.1) p.2)
  have equal : ∑ p, F true p = ∑ p, F false p := by
    refine (E.sum_comp (F true)).symm.trans (sum_congr rfl fun p _ => ?_)
    have first : Fin.cons true (E p).1 =
        fun i : Fin (n+1) => !(Fin.cons (α := fun _ => Bool) false p.1 i) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp only [Fin.cons_succ]; rfl
    unfold F
    rw [first]
    exact congrArg g (lcs_compl (Fin.cons false p.1) p.2)
  rw [← fold_avg_equiv e]
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat]
  change ((∑ p, F true p) + ∑ p, F false p) / (2 * _) = _
  rw [equal, ← two_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem folded_mgf {n : ℕ} (hn : 0 < n) (s : ℝ) :
    avg (fun p : WordPair n => Real.exp (s * ((lcs p.1 p.2 : ℝ) - expectedLcs n))) ≤
      Real.cosh (s/2) ^ (2*n-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let f (p : Word k × Word (k+1)) := (lcs (Fin.cons false p.1) p.2 : ℝ)
  have mean : expectedLcs (k+1) = avg f := fold_average k (fun x => x)
  rw [mean, fold_average k (fun x => Real.exp (s * ((x : ℝ) - avg f))),
    show 2*(k+1)-1 = k+(k+1) by omega]
  refine words_mgf f ?_ s
  rintro ⟨x,y⟩ ⟨x',y'⟩ (⟨⟨i,h⟩,rfl⟩ | ⟨rfl,h⟩)
  · refine one_bit_lipschitz _ _ _ ⟨i.succ,fun j hj => ?_⟩
    cases j using Fin.cases with
    | zero => rfl
    | succ j => simpa only [Fin.cons_succ] using h j (fun eq => hj (congrArg Fin.succ eq))
  · unfold f
    rw [lcs_comm _ y, lcs_comm _ y']
    exact one_bit_lipschitz _ _ _ h

end LCSThreshold
