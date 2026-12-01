module

public import Phylogenetics.Tree.Splits
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Exact fixed-tree identification probability and the five-taxon repair.
    Trees are actual binary split families. Equality of restrictions is
    tested by their displayed quartets on the observed taxa. -/
@[expose] public noncomputable section
open Finset Phylogenetics Filter
open scoped Classical Topology
namespace FixedTree
variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev SplitTree (X : Type*) := Finset (Finset X)

def agrees (T U : SplitTree X) (Y : Finset X) : Prop :=
  ∀ s : QuartetTree X, s.taxa ⊆ Y → (Displays T s ↔ Displays U s)

def rivals (T : SplitTree X) : Finset (SplitTree X) :=
  univ.filter (fun U => IsBinaryTree U ∧ U ≠ T)

def uniquelyIdentified (T : SplitTree X) {m : ℕ} (rows : Fin m → Finset X) : Prop :=
  ∀ U ∈ rivals T, ¬∀ i, agrees T U (rows i)

def rowWeight (p : ℝ) (Y : Finset X) : ℝ :=
  p^Y.card * (1-p)^(Yᶜ.card)

theorem sum_rowWeight (p : ℝ) : ∑ Y : Finset X, rowWeight p Y = 1 := by
  simpa [rowWeight] using (Fintype.prod_add (fun _ : X => p) (fun _ => 1-p)).symm

def ind (P : Prop) : ℝ := if P then 1 else 0

def success (T : SplitTree X) (p : ℝ) (m : ℕ) : ℝ :=
  ∑ rows : Fin m → Finset X,
    ind (uniquelyIdentified T rows) * ∏ i, rowWeight p (rows i)

def commonMass (T : SplitTree X) (A : Finset (SplitTree X)) (p : ℝ) : ℝ :=
  ∑ Y : Finset X, if ∀ U ∈ A, agrees T U Y then rowWeight p Y else 0

private theorem indicator_prod {I : Type*} (S : Finset I) (P : I → Prop) :
    (∏ i ∈ S, ind (P i)) = ind (∀ i ∈ S, P i) := by
  classical
  by_cases h : ∀ i ∈ S, P i
  · simp only [ind, ite_eq_left h]
    exact Finset.prod_eq_one (fun i hi => ite_eq_left (h i hi))
  · simp only [ind, ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right hn)

private theorem expand {I : Type*} (S : Finset I) (P : I → Prop) :
    ind (∀ i ∈ S, ¬P i) =
      ∑ A ∈ S.powerset, (-1 : ℝ)^A.card * ind (∀ i ∈ A, P i) := by
  classical
  rw [← indicator_prod S (fun i => ¬ P i)]
  have hh (i : I) : ind (¬ P i) = -ind (P i) + 1 := by
    by_cases h : P i <;> simp [ind, h]
  simp_rw [hh]
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro A _
  simp [Finset.prod_neg, indicator_prod]

private theorem agree_mass_pow (T : SplitTree X) (A : Finset (SplitTree X)) (p : ℝ) (m : ℕ) :
    (∑ rows : Fin m → Finset X,
      ind (∀ U ∈ A, ∀ i, agrees T U (rows i)) *
        ∏ i, rowWeight p (rows i)) = commonMass T A p ^ m := by
  have hp : commonMass T A p ^ m = ∏ _ : Fin m, commonMass T A p := by simp
  rw [hp]
  simp only [commonMass, Fintype.prod_sum]
  apply Fintype.sum_congr
  intro rows
  change _ = ∏ i, (if ∀ U ∈ A, agrees T U (rows i) then rowWeight p (rows i) else 0)
  simp only [ind]
  by_cases h : ∀ U ∈ A, ∀ i, agrees T U (rows i)
  · rw [ite_eq_left h, one_mul]
    exact Finset.prod_congr rfl (fun i _ => (ite_eq_left (fun U hU => h U hU i)).symm)
  · rw [ite_eq_right h, zero_mul]
    push Not at h
    obtain ⟨U, hU, i, bad⟩ := h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right (fun hp => bad (hp U hU)))).symm

/-- Inclusion-exclusion over actual rival trees, valid for arbitrary fixed
    shape, any number of loci and Bernoulli taxon sampling probability. -/
theorem exact_fixed_tree (T : SplitTree X) (p : ℝ) (m : ℕ) :
    success T p m = ∑ A ∈ (rivals T).powerset, (-1 : ℝ)^A.card * commonMass T A p ^ m := by
  unfold success
  calc
    _ = ∑ rows : Fin m → Finset X, (∑ A ∈ (rivals T).powerset, (-1 : ℝ)^A.card *
        ind (∀ U ∈ A, ∀ i, agrees T U (rows i))) * ∏ i, rowWeight p (rows i) := by
      apply Fintype.sum_congr
      intro rows
      exact congrArg (fun v : ℝ => v * ∏ i, rowWeight p (rows i))
        (expand (rivals T) (fun U => ∀ i, agrees T U (rows i)))
    _ = _ := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro A _
      rw [← Finset.mul_sum, agree_mass_pow]


namespace Five

/-- A five-leaf binary tree is the cherry partner of 0 on leaves 0--3,
    together with the edge onto which leaf 4 is grafted (4 is the central edge). -/
abbrev Tree := Fin 3 × Fin 5

def leftPair (q : Fin 3) (x : Fin 5) : Bool := x == 0 || x.val == q.val + 1

def cherries (t : Tree) : (Fin 5 → Bool) × (Fin 5 → Bool) :=
  let l := leftPair t.1
  let r := fun x => x != 4 && !l x
  if t.2 == 4 then (l,r)
  else (fun x => x == t.2 || x == 4, if l t.2 then r else l)

def display (t : Tree) (a b c d : Fin 5) : Bool :=
  let test := fun (s : Fin 5 → Bool) =>
    (s a == s b) && (s c == s d) && (s a != s c)
  test (cherries t).1 || test (cherries t).2

def quartet (t : Tree) (a b c d : Fin 5) : Bool × Bool :=
  (display t a b c d, display t a c b d)

def profile (t : Tree) :=
  (quartet t 1 2 3 4, quartet t 0 2 3 4, quartet t 0 1 3 4)

def outsideCherry (t : Tree) : Bool :=
  ((cherries t).1 3 && (cherries t).1 4) ||
  ((cherries t).2 3 && (cherries t).2 4)

/-- The only ambiguous three-quartet profile has the two outsiders, 3 and 4,
    in a cherry. The exact fiber then consists of the three resolutions of 0,1,2. -/
theorem repair_profile :
    ∀ s t : Tree, profile s = profile t ↔
      (s = t ∨ (outsideCherry s = true ∧ outsideCherry t = true)) := by
  decide +kernel

end Five

/-- If n a^m stays bounded and m diverges, an O(n)-sized family of events
    with per-locus joint miss probability b<a has total probability o(1).
    Here n is the number of leaves, a=1-p³ and b=1-2p³+p⁴. -/
theorem pair_errors_vanish (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hba : b < a)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (C : ℝ)
    (hC : ∀ᶠ n : ℕ in atTop, (n : ℝ) * a ^ m n ≤ C) :
    Tendsto (fun n : ℕ => (n : ℝ) * b ^ m n) atTop (𝓝 0) := by
  have hratio := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hb ha.le) ((div_lt_one ha).mpr hba)).comp hm
  have hu := (tendsto_const_nhds (x := C)).mul hratio
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [hC] with n hn
    change (n : ℝ) * b ^ m n ≤ C * (b / a) ^ m n
    convert mul_le_mul_of_nonneg_right hn (pow_nonneg (div_nonneg hb ha.le) (m n)) using 1
    rw [div_pow]
    field_simp

/-- The critical limit for the independent pendant-deficit factor when the
    sequence is indexed by its number k of disjoint pendant triples. -/
theorem pendant_window (miss : ℕ → ℝ) (lam : ℝ)
    (h : Tendsto (fun k : ℕ => (k : ℝ) * miss k) atTop (𝓝 lam)) :
    Tendsto (fun k : ℕ => (1 - miss k) ^ k) atTop (𝓝 (Real.exp (-lam))) := by
  have hneg : Tendsto (fun k : ℕ => (k : ℝ) * (-miss k)) atTop (𝓝 (-lam)) := by
    convert h.neg using 1
    funext k
    ring
  simpa [sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hneg

end FixedTree
