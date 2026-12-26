module
public import RMNetwork.Switch
public import RMNetwork.Span
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

private lemma suffix_last {n r q : ℕ} (N : Network n r) (μ p : ℝ)
    (tot : ∀ s, ∑ x : Pattern n q, emission N μ s x = 1)
    (w : List (Pattern n q)) (a : Choice r) :
    (∑ x, suffixLaw N μ p (w ++ [x]) a) = suffixLaw N μ p w a := by
  induction w generalizing a with
  | nil =>
    simp only [List.nil_append, suffixLaw, mul_one]
    rw [sum_comm]
    simp_rw [← mul_sum, tot, mul_one, transition_total]
  | cons b w ih =>
    simp only [List.cons_append, suffixLaw]
    rw [sum_comm]
    simp_rw [← mul_sum, ih]

private lemma word_last {n r q : ℕ} (N : Network n r) (μ p : ℝ)
    (tot : ∀ s, ∑ x : Pattern n q, emission N μ s x = 1)
    (w : List (Pattern n q)) :
    (∑ x, wordLaw N μ p (w ++ [x])) = wordLaw N μ p w := by
  simp_rw [word_mean, ← sum_div]
  rw [sum_comm]
  simp_rw [suffix_last N μ p tot]

private lemma word_agree {n r t q k : ℕ} (N : Network n r) (M : Network n t)
    (μ p μ' p' : ℝ)
    (tot : ∀ s, ∑ x : Pattern n q, emission N μ s x = 1)
    (tot' : ∀ s, ∑ x : Pattern n q, emission M μ' s x = 1)
    (block : ∀ w : Word n q k, wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w))
    (w : List (Pattern n q)) (hw : w.length ≤ k) :
    wordLaw N μ p w = wordLaw M μ' p' w := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hw
  clear hw
  induction d generalizing w with
  | zero =>
    rw [Nat.add_zero] at hd
    subst k
    simpa using block w.get
  | succ d ih =>
    rw [← word_last N μ p tot, ← word_last M μ' p' tot']
    refine sum_congr rfl fun x _ => ih _ ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private lemma transition_zero {r : ℕ} (a b : Choice r) :
    transition 0 a b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [h, transition]
  rw [ite_eq_right h, transition]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private lemma transition_injective {r : ℕ} {p : ℝ} (hp : p ≠ 1/2) :
    Function.Injective (fun z : Choice r → ℝ => fun a =>
      ∑ b, transition p a b * z b) := by
  let u := p / (2*p-1)
  have comb : u + p - 2*u*p = 0 := by
    have h : 2*p-1 ≠ 0 := by intro he; apply hp; linarith
    linarith only [show u * (2*p-1) = p from div_mul_cancel₀ _ h]
  have undo (z : Choice r → ℝ) (a : Choice r) :
      (∑ b, transition u a b * (∑ c, transition p b c * z c)) = z a := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, transition_comp, comb, transition_zero]
    simp
  intro z z' eq
  funext a
  rw [← undo z a, ← undo z' a]
  exact sum_congr rfl fun b _ => congrArg (transition u a b * ·) (congrFun eq b)

private lemma support_inclusion {Ω : Type} [DecidableEq Ω] {r t : ℕ} (E : Choice r → Ω)
    (F : Choice t → Ω)
    (agree : ∀ x, (∑ i, if E i = x then 1 else 0) / (2^r : ℝ) =
      (∑ i, if F i = x then 1 else 0) / (2^t : ℝ))
    (s : Choice r) : ∃ a, E s = F a := by
  by_contra! h
  have pos : 0 < (∑ i, if E i = E s then 1 else 0) / (2^r : ℝ) := by
    apply div_pos _ (by positivity)
    exact sum_pos' (fun i _ => by split <;> norm_num) ⟨s, mem_univ _, by simp⟩
  rw [agree] at pos
  have ne (i : Choice t) : F i ≠ E s := (h i).symm
  simp [ne] at pos

private lemma diagonal_fiber {Ω : Type} [DecidableEq Ω] {r : ℕ}
    (E : Choice r → Ω) (inj : Function.Injective E)
    (p : ℝ) (s : Choice r) :
    (∑ i, if E i = E s then ∑ j, transition p i j * (if E j = E s then 1 else 0)
       else 0) = (1-p)^r := by
  simp [inj.eq_iff, transition]

theorem hidden_law {n r t q k : ℕ} (N : Network n r) (M : Network n t)
    (μ p μ' p' : ℝ) (params : Admissible q μ p) (params' : Admissible q μ' p')
    (tot : ∀ s, ∑ x : Pattern n q, emission N μ s x = 1)
    (tot' : ∀ s, ∑ x : Pattern n q, emission M μ' s x = 1)
    (len : 2^r + 2^t ≤ k)
    (block : ∀ w : Word n q k, wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w)) :
    (∀ s, ∃ a, emission (q := q) N μ s = emission M μ' a) ∧
    (∀ a, ∃ s, emission (q := q) N μ s = emission M μ' a) ∧
    (Function.Injective (emission (q := q) N μ) → Function.Injective (emission (q := q) M μ') →
     r = t → 0 < r → p = p') := by
  let E : (Choice r ⊕ Choice t) → Pattern n q → ℝ :=
    Sum.elim (emission N μ) (emission M μ')
  let f (w : List (Pattern n q)) : (Choice r ⊕ Choice t) → ℝ :=
    Sum.elim (suffixLaw N μ p w) (suffixLaw M μ' p' w)
  let T : ((Choice r ⊕ Choice t) → ℝ) →ₗ[ℝ] ((Choice r ⊕ Choice t) → ℝ) :=
    { toFun := fun z => Sum.elim
        (fun a => ∑ b, transition p a b * z (.inl b))
        (fun a => ∑ b, transition p' a b * z (.inr b))
      map_add' := by
        intro z z'
        funext i
        cases i <;> simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro c z
        funext i
        cases i <;> simp [mul_sum, mul_left_comm] }
  let L : ((Choice r ⊕ Choice t) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => (∑ a, z (.inl a)) / (2^r : ℝ) - (∑ a, z (.inr a)) / (2^t : ℝ)
      map_add' := by
        intro z z'
        simp [sum_add_distrib, add_div]
        ring
      map_smul' := by
        intro c z
        simp [← mul_sum, mul_sub, mul_div_assoc] }
  have total (i : Choice r ⊕ Choice t) : ∑ a, E i a = 1 := by
    cases i with
    | inl a => exact tot a
    | inr a => exact tot' a
  have inv : Function.Injective T := by
    intro z z' he
    funext i
    cases i with
    | inl a =>
      have eq := transition_injective (r := r) params.2.2.2.2
        (a₁ := fun b => z (.inl b)) (a₂ := fun b => z' (.inl b))
        (funext fun b => congrFun he (.inl b))
      exact congrFun eq a
    | inr a =>
      have eq := transition_injective (r := t) params'.2.2.2.2
        (a₁ := fun b => z (.inr b)) (a₂ := fun b => z' (.inr b))
        (funext fun b => congrFun he (.inr b))
      exact congrFun eq a
  have start : f [] = 1 := by
    funext i
    cases i <;> simp [f, suffixLaw]
  have step (a : Pattern n q) (w : List (Pattern n q)) :
      f (a :: w) = T (fun i => E i a * f w i) := by
    funext i
    cases i <;> simp [f, T, E, suffixLaw, mul_assoc]
  have zero (w : List (Pattern n q)) (hw : w.length ≤ Fintype.card (Choice r ⊕ Choice t)) :
      L (f w) = 0 := by
    have h : w.length ≤ k := hw.trans (by simpa [Choice] using len)
    have agree := word_agree N M μ p μ' p' tot tot' block w h
    rw [word_mean, word_mean] at agree
    exact sub_eq_zero.mpr agree
  have cell (x : Pattern n q → ℝ) :=
    hidden_identification E T L f total inv start step zero x x
  have masses (x : Pattern n q → ℝ) :
      (∑ i, if emission N μ i = x then 1 else 0) / (2^r : ℝ) =
      (∑ i, if emission M μ' i = x then 1 else 0) / (2^t : ℝ) :=
    sub_eq_zero.mp (cell x).1
  have left := support_inclusion (Ω := Pattern n q → ℝ)
    (emission N μ) (emission M μ') masses
  have right := support_inclusion (Ω := Pattern n q → ℝ)
    (emission M μ') (emission N μ) (fun x => (masses x).symm)
  refine ⟨left, fun a => (right a).imp fun _ h => h.symm, ?_⟩
  intro inj inj' rt hr
  subst t
  let s : Choice r := fun _ => false
  obtain ⟨a,ha⟩ := left s
  have eq (x : Pattern n q → ℝ) :
      (∑ i, if emission N μ i = x then
        ∑ j, transition p i j * (if emission N μ j = x then 1 else 0) else 0) =
      (∑ i, if emission M μ' i = x then
        ∑ j, transition p' i j * (if emission M μ' j = x then 1 else 0) else 0) :=
    (div_left_inj₀ (by positivity : (2^r : ℝ) ≠ 0)).mp (sub_eq_zero.mp (cell x).2)
  have e := eq (emission N μ s)
  rw [diagonal_fiber _ inj, ha, diagonal_fiber _ inj'] at e
  have hp := (pow_left_inj₀ (sub_nonneg.mpr params.2.2.2.1.le)
    (sub_nonneg.mpr params'.2.2.2.1.le) hr.ne').mp e
  exact sub_right_injective hp

end RMNetwork
