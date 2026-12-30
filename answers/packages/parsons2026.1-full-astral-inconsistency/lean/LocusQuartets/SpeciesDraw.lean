module

public import LocusQuartets.SpeciesProjection
public import LocusQuartets.KingmanBoundedLaw

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Kingman.Bounded
open scoped NNReal

/-- A finite sample space, its probability mass, and a random variable. -/
structure Draw (α : Type*) where
  space : Type
  [finite : Fintype space]
  prob : space → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  total : ∑ i, prob i = 1
  value : space → α

attribute [instance] Draw.finite

namespace Draw

variable {α β : Type*}

def point (x : α) : Draw α where
  space := Unit
  prob _ := 1
  nonneg _ := zero_le_one
  total := by simp
  value _ := x

def bind (a : Draw α) (f : α → Draw β) : Draw β where
  space := Σ i : a.space, (f (a.value i)).space
  prob ij := a.prob ij.1 * (f (a.value ij.1)).prob ij.2
  nonneg ij := mul_nonneg (a.nonneg _) (nonneg _ _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,Draw.total,mul_one]
  value ij := (f (a.value ij.1)).value ij.2

def map (a : Draw α) (f : α → β) : Draw β where
  space := a.space
  prob := a.prob
  nonneg := a.nonneg
  total := a.total
  value i := f (a.value i)

def mean (a : Draw α) (f : α → ℝ) := ∑ i, a.prob i * f (a.value i)

theorem mean_point (x : α) (f : α → ℝ) : (point x).mean f = f x := by
  change (∑ _i : Unit, (1 : ℝ) * f x) = f x
  simp

theorem mean_bind (a : Draw α) (g : α → Draw β) (f : β → ℝ) :
    (a.bind g).mean f = a.mean (fun x => (g x).mean f) := by
  change (∑ ij : Σ i : a.space, (g (a.value i)).space, a.prob ij.1 *
    (g (a.value ij.1)).prob ij.2 * f ((g (a.value ij.1)).value ij.2)) = _
  rw [Fintype.sum_sigma]
  simp only [mean,Finset.mul_sum,mul_assoc]

theorem mean_map (a : Draw α) (g : α → β) (f : β → ℝ) :
    (a.map g).mean f = a.mean (fun x => f (g x)) := rfl

theorem mean_const (a : Draw α) (c : ℝ) : a.mean (fun _ => c) = c := by
  rw [mean,← Finset.sum_mul,a.total,one_mul]

theorem mean_congr (a : Draw α) {f g : α → ℝ} (h : ∀ x, f x = g x) : a.mean f = a.mean g :=
  congrArg a.mean (funext h)

theorem mean_pos (a : Draw α) {f : α → ℝ} (h : ∀ x, 0 < f x) : 0 < a.mean f := by
  obtain ⟨i,hi,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (a.total.trans_ne one_ne_zero)
  exact (mul_pos (lt_of_le_of_ne (a.nonneg i) (Ne.symm hp)) (h (a.value i))).trans_le
    (Finset.single_le_sum (fun j _ => mul_nonneg (a.nonneg j) (h (a.value j)).le) hi)

theorem mean_mono (a : Draw α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : a.mean f ≤ a.mean g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (a.nonneg i)

theorem mean_mul (a : Draw α) (f : α → ℝ) (c : ℝ) :
    a.mean (fun x => f x * c) = a.mean f * c := by
  simp only [mean,Finset.sum_mul,mul_assoc]

theorem mean_add (a : Draw α) (f g : α → ℝ) :
    a.mean (fun x => f x + g x) = a.mean f + a.mean g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem mean_sub (a : Draw α) (f g : α → ℝ) :
    a.mean (fun x => f x - g x) = a.mean f - a.mean g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

end Draw

namespace CountLaw

/-- Probability that a population ends with a given positive number of
lineages, calculated by uniformizing the Kingman pair mergers. -/
def test {n : ℕ} (i : Fin n) (j : ℕ) : ℝ := if j = i.val+1 then 1 else 0

theorem test_prob {n : ℕ} (i : Fin n) : Probability (test i) := by
  intro j
  unfold test
  split <;> simp

variable (N : Capacity) {n : ℕ}

theorem tick_law (g : Test) (k j : ℕ) (hj : 1 ≤ j) (hle : j ≤ n) :
    ∑ i : Fin n, (tick N)^[k] (test i) j * g (i.val+1) = (tick N)^[k] g j := by
  induction k generalizing j with
  | zero =>
    let i : Fin n := ⟨j-1,by omega⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [test,i,Nat.sub_add_cancel hj]
    · intro a _ ha
      have hn : j ≠ a.val + 1 := by
        intro h
        apply ha
        apply Fin.ext
        unfold i
        dsimp
        omega
      simp [test,hn]
  | succ k ih =>
    simp only [Function.iterate_succ_apply',tick,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    by_cases h : j = 1
    · subst j
      have he : active N 1 = 0 := by
        rw [active_eq (le_trans (by decide : 1 ≤ 2) N.property)]
        simp [Kingman.visibleFraction,Kingman.pairs_card]
      rw [he,ih _ hj hle]
      ring
    · rw [ih _ hj hle,ih _ (by omega) (by omega)]

theorem tick_sum (k j : ℕ) (hj : 1 ≤ j) (hle : j ≤ n) :
    ∑ i : Fin n, (tick N)^[k] (test i) j = 1 := by
  have hc : (tick N)^[k] (fun _ => 1) = fun _ => 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      funext n
      unfold tick
      ring
  simpa only [hc,mul_one] using tick_law N (fun _ => 1) k j hj hle

def prob (e : Population) {n : ℕ} (i : Fin n) : ℝ := evolve N e.units (test i) n

theorem prob_sum (e : Population) (n : ℕ) (hn : 1 ≤ n) : ∑ i : Fin n, prob N e i = 1 := by
  let p (i : Fin n) (k : ℕ) := weight N e.units k * (tick N)^[k] (test i) n
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSum (p i) (prob N e i) :=
    fun i _ => average_sum N e.units (f := fun k => (tick N)^[k] (test i) n)
      (fun k => ticks_bounds N k (test_prob i) n)
  have hs := hasSum_sum h
  have hsum (k : ℕ) : ∑ i, p i k = weight N e.units k := by
    simp only [p,← Finset.mul_sum,tick_sum N k n hn le_rfl,mul_one]
  simp_rw [hsum] at hs
  exact hs.unique (weight_sum N e.units)

/-- Draw a positive count no larger than the input. The capacity is
the count of descendant species, raised to two for a pendant branch. -/
abbrev Size (k : ℕ) := {i : ℕ // 1 ≤ i ∧ i ≤ k}

def through {k : ℕ} (e : Population) (a : Size k) : Draw (Size k) where
  space := Fin a.val
  prob := prob ⟨max k 2,le_max_right _ _⟩ e
  nonneg i := (evolve_prob _ _ (test_prob i) _).1
  total := prob_sum _ _ _ a.property.1
  value i := ⟨i.val+1,Nat.succ_pos _,le_trans i.isLt a.property.2⟩

theorem through_law {k : ℕ} (e : Population) (a : Size k) (g : Test) (hg : Probability g) :
    (through e a).mean (fun b => g b.val) =
      evolve ⟨max k 2,le_max_right _ _⟩ e.units g a.val := by
  let N : Capacity := ⟨max k 2,le_max_right _ _⟩
  let p (i : Fin a.val) (j : ℕ) := weight N e.units j * (tick N)^[j] (test i) a.val * g (i.val+1)
  have h : ∀ i ∈ (Finset.univ : Finset (Fin a.val)),
      HasSum (p i) (prob N e i * g (i.val+1)) :=
    fun i _ => (average_sum N e.units (f := fun j => (tick N)^[j] (test i) a.val)
      (fun j => ticks_bounds N j (test_prob i) a.val)).mul_right _
  have hs := hasSum_sum h
  have hsum (j : ℕ) : ∑ i, p i j = weight N e.units j * (tick N)^[j] g a.val := by
    simp only [p,mul_assoc,← Finset.mul_sum,tick_law N g j a.val a.property.1 le_rfl]
  simp_rw [hsum] at hs
  exact hs.unique (average_sum N e.units (f := fun j => (tick N)^[j] g a.val)
    (fun j => ticks_bounds N j hg a.val))

end CountLaw
end LocusQuartets.Species
