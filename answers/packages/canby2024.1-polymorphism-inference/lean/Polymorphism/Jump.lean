module
public import Polymorphism.Kernel
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {B : ℕ}

lemma ratesNonneg (r : Rates) (s : Fin 3) (x y : State B) :
    0 ≤ eventRate r s x y := by
  rcases x with ⟨A,c⟩|k
  · simp only [eventRate]
    apply add_nonneg
    · split
      · exact r.birth_pos.le
      · exact le_rfl
    split
    · apply sum_nonneg
      intro a _
      split
      · exact div_nonneg (r.death_nonneg _) (by positivity)
      · exact le_rfl
    exact le_rfl
  exact le_rfl

lemma generatorOK (r : Rates) (s : Fin 3) :
    stochasticGenerator (generator (budget := B) r s) := by
  constructor
  · intro i j ne
    simpa [generator, ne] using ratesNonneg r s i j
  intro i
  let w := fun j => if j = i then 0 else eventRate r s i j
  have form (j : State B) : generator r s i j = w j - (if j = i then ∑ z, w z else 0) := by
    by_cases e : j = i
    · subst j
      simp [generator,w]
    simp [generator,w,e,Ne.symm e]
  simp_rw [form, sum_sub_distrib]
  simp

lemma boundPos (r : Rates) (B : ℕ) : 0 < exitBound r B :=
  add_pos_of_pos_of_nonneg r.birth_pos (sum_nonneg fun _ _ => r.death_nonneg _)

lemma cleanOK (r : Rates) (s : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    cleanTransition (budget := B) r s t ∈ Matrix.rowStochastic ℝ (State B) :=
  stochasticKernel (generatorOK r s) (boundPos r B) ht

lemma cleanComp (r : Rates) (s : Fin 3) (t u : ℝ) :
    cleanTransition (budget := B) r s (t+u) =
    cleanTransition r s t * cleanTransition r s u :=
  compose _ _ _ _ (boundPos _ _)

def beta (r : Rates) (n : ℕ) :=
  if 0 < n ∧ r.capacity.all (fun k => decide (n < k)) then r.birth else 0

def delta (r : Rates) (n : ℕ) :=
  if 1 < n then r.death n / (n : ℝ) else 0

lemma betaNonneg (r : Rates) (n : ℕ) : 0 ≤ beta r n := by
  unfold beta
  split
  · exact r.birth_pos.le
  exact le_rfl

lemma deltaNonneg (r : Rates) (n : ℕ) : 0 ≤ delta r n := by
  unfold delta
  split
  · exact div_nonneg (r.death_nonneg _) (by positivity)
  exact le_rfl

lemma eventSum (r : Rates) (s : Fin 3) (A : Finset (Label B)) (c : Fin (B+1))
    (f : State B → ℝ) :
    (∑ y, eventRate r s (.inl (A,c)) y * f y) =
      beta r A.card * f (birthTarget s A c) +
      delta r A.card * ∑ a ∈ A, f (.inl (A.erase a,c)) := by
  have form (y : State B) :
      eventRate r s (.inl (A,c)) y * f y =
        (if y = birthTarget s A c then beta r A.card * f y else 0) +
        ∑ a ∈ A, if y = .inl (A.erase a,c) then delta r A.card * f y else 0 := by
    simp only [eventRate, beta, delta, Finset.card_pos, add_mul, ite_mul, zero_mul, sum_mul]
    congr 1
    · by_cases h : y = birthTarget s A c <;> simp [h]
    by_cases h : 1 < A.card <;> simp [h]
  simp_rw [form,sum_add_distrib]
  rw [sum_comm (s := univ) (t := A), mul_sum]
  simp

def stepP (r : Rates) (s : Fin 3) (b : ℝ) : Matrix (State B) (State B) ℝ :=
  1 + b⁻¹ • generator r s

lemma stepForm (r : Rates) (s : Fin 3) (b : ℝ) (hb : 0 < b) (f : State B → ℝ)
    (x : State B) :
    b * avg (stepP r s b) f x =
      b * f x + ∑ y, eventRate r s x y * (f y - f x) := by
  have split (y : State B) :
      generator r s x y * f y =
      (if y = x then 0 else eventRate r s x y * f y) -
      (if y = x then (∑ z, if z = x then 0 else eventRate r s x z) * f x else 0) := by
    by_cases h : y = x
    · subst y
      simp only [generator, ↓reduceIte,neg_mul,zero_sub]
    simp [generator,h,Ne.symm h]
  have gen : ∑ y, generator r s x y * f y =
      ∑ y, eventRate r s x y * (f y - f x) := by
    simp_rw [split, sum_sub_distrib]
    rw [sum_ite_eq' univ x, ite_eq_left (mem_univ x), sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    by_cases e : y = x <;> simp [e,mul_sub]
  unfold stepP avg
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum]
  rw [gen]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  field_simp

lemma stepKill (r : Rates) (s : Fin 3) (b : ℝ) (hb : 0 < b) (f : State B → ℝ) :
    avg (stepP r s b) f killed = f killed := by
  apply mul_left_cancel₀ hb.ne'
  rw [stepForm _ _ _ hb]
  simp [killed,eventRate]

lemma stepLive (r : Rates) (s : Fin 3) (b : ℝ) (hb : 0 < b) (f : State B → ℝ)
    (A : Finset (Label B)) (c : Fin (B+1)) :
    b * avg (stepP r s b) f (.inl (A,c)) =
      (b - beta r A.card - A.card * delta r A.card) * f (.inl (A,c)) +
      beta r A.card * f (birthTarget s A c) +
      delta r A.card * ∑ a ∈ A, f (.inl (A.erase a,c)) := by
  rw [stepForm _ _ _ hb, eventSum r s A c (fun y => f y - f (.inl (A,c)))]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

end Polymorphism
