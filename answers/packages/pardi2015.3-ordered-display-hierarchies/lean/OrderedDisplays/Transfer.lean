module

public import OrderedDisplays.Window
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Chain

variable {H K X : Type} [Fintype H] [Fintype K] (P : Chain H) (Q : Chain K)

def difference (P : Chain H) (Q : Chain K) : Chain (H ⊕ K) where
  prior := Sum.elim P.prior (fun i => -Q.prior i)
  jump k := Sum.elim
    (fun i => Sum.elim (P.jump k i) (fun _ => 0))
    (fun i => Sum.elim (fun _ => 0) (Q.jump k i))

lemma advance_inl (f : H ⊕ K → ℝ) (i : H) :
    (P.difference Q).advance 1 f (.inl i) = P.advance 1 (fun x => f (.inl x)) i := by
  simp [advance,difference,Fintype.sum_sum_type]

lemma advance_inr (f : H ⊕ K → ℝ) (i : K) :
    (P.difference Q).advance 1 f (.inr i) = Q.advance 1 (fun x => f (.inr x)) i := by
  simp [advance,difference,Fintype.sum_sum_type]

lemma difference_invertible (hp : P.invertible) (hq : Q.invertible) :
    (P.difference Q).invertible := by
  intro f g h
  have h₁ : (fun i => f (.inl i)) = (fun i => g (.inl i)) := by
    apply hp
    funext i
    rw [← advance_inl P Q f,← advance_inl P Q g,h]
  have h₂ : (fun i => f (.inr i)) = (fun i => g (.inr i)) := by
    apply hq
    funext i
    rw [← advance_inr P Q f,← advance_inr P Q g,h]
  funext i
  cases i with
  | inl i => exact congrFun h₁ i
  | inr i => exact congrFun h₂ i

lemma likelihood_inl (e : H → X → ℝ) (f : K → X → ℝ) (w : List X) :
    (fun i => (P.difference Q).likelihood (Sum.elim e f) w (.inl i)) = P.likelihood e w := by
  induction w with
  | nil => rw [likelihood,likelihood]; rfl
  | cons x w ih =>
    funext i
    simp only [likelihood,advance_inl,ih]
    rfl

lemma likelihood_inr (e : H → X → ℝ) (f : K → X → ℝ) (w : List X) :
    (fun i => (P.difference Q).likelihood (Sum.elim e f) w (.inr i)) = Q.likelihood f w := by
  induction w with
  | nil => rw [likelihood,likelihood]; rfl
  | cons x w ih =>
    funext i
    simp only [likelihood,advance_inr,ih]
    rfl

lemma law_difference (e : H → X → ℝ) (f : K → X → ℝ) (w : List X) :
    (P.difference Q).law (Sum.elim e f) w = P.law e w - Q.law f w := by
  simp only [law,mean,Fintype.sum_sum_type,congrFun (P.likelihood_inl Q e f w),
    congrFun (P.likelihood_inr Q e f w)]
  simp [difference,Finset.sum_neg_distrib,sub_eq_add_neg]

/-- Recover arbitrary joint tests of the conditional distributions from finite site laws. -/
theorem emission_lift [Nonempty H] [Fintype X] (e : H → X → ℝ) (f : K → X → ℝ)
    (hp : P.invertible) (hq : Q.invertible) (he : ∀ i, ∑ x, e i x = 1)
    (hf : ∀ i, ∑ x, f i x = 1) :
    (∀ w : List X, w.length < Fintype.card H + Fintype.card K → P.law e w = Q.law f w) ↔
    (∀ w : List ((X → ℝ) → ℝ), P.test e w = Q.test f w) := by
  constructor
  · intro h w
    have norm : ∀ i, ∑ x, Sum.elim e f i x = 1 := by
      rintro (i|i)
      · exact he i
      · exact hf i
    have hz : ∀ w : List X, w.length < Fintype.card (H ⊕ K) →
        (P.difference Q).law (Sum.elim e f) w = 0 := by
      intro v hv
      rw [law_difference,sub_eq_zero]
      apply h
      simpa only [Fintype.card_sum] using hv
    have hi := zero_signal (P.difference_invertible Q hp hq) norm hz w
    have eq : (fun i (g : (X → ℝ) → ℝ) => g (Sum.elim e f i)) =
        Sum.elim (fun i g => g (e i)) (fun i g => g (f i)) := by
      funext i g
      cases i <;> rfl
    rw [test,eq,law_difference,sub_eq_zero] at hi
    exact hi
  · intro h w hw
    clear hw
    have aux : ∀ (A : Type) [Fintype A] (R : Chain A) (u : A → X → ℝ),
        R.test u (w.map (fun x v => v x)) = R.law u w := by
      intro A inst R u
      have eq : R.likelihood (fun i (g : (X → ℝ) → ℝ) => g (u i)) (w.map (fun x v => v x)) =
          R.likelihood u w := by
        induction w with
        | nil => simp [likelihood]
        | cons x w ih => rw [List.map_cons,likelihood,likelihood,ih]
      unfold test law
      rw [eq]
    rw [← aux H P e,← aux K Q f,h]

variable {P}

lemma advance_one (hp : P.Stationary) (k : ℕ) : P.advance k 1 = 1 := by
  funext i
  simp [advance,hp.row]

lemma advance_succ (hp : P.Stationary) (k : ℕ) (f : H → ℝ) :
    P.advance (k+1) f = P.advance 1 (P.advance k f) := by
  funext i
  simp only [advance,hp.next k,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma advance_zero (hp : P.Stationary) (f : H → ℝ) : P.advance 0 f = f := by
  classical
  funext i
  simp [advance,hp.init,ite_mul]

lemma test_one (hp : P.Stationary) (e : H → X → ℝ) (g : (X → ℝ) → ℝ) :
    P.test e [g] = P.mean (fun i => g (e i)) := by
  simp [test,law,likelihood,advance_one hp]

lemma test_pair (hp : P.Stationary) (e : H → X → ℝ) (k : ℕ) (f g : (X → ℝ) → ℝ) :
    P.test e (f :: (List.replicate k 1 ++ [g])) =
      P.pair (k+1) (fun i => f (e i)) (fun i => g (e i)) := by
  have aux : P.likelihood (fun i (g : (X → ℝ) → ℝ) => g (e i))
      (List.replicate k 1 ++ [g]) = P.advance k (fun i => g (e i)) := by
    induction k with
    | zero => simp [likelihood,advance_one hp,advance_zero hp]
    | succ k ih =>
      rw [List.replicate_succ,List.cons_append,likelihood,ih,advance_succ hp k]
      simp
  rw [test,law,likelihood,aux,pair,advance_succ hp k]

end Chain

end OrderedDisplays
