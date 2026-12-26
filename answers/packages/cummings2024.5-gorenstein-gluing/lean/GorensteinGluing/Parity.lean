import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.ZMod.Defs

/-!
# Boundary parity on arbitrary finite trees

A tree is built by repeatedly attaching a new leaf to an existing vertex.  This
is an actual tree representation, not a hypothesis about an incidence rank.
The new vertex and edge get index zero; old indices are shifted by `Fin.succ`.
All maps and the inverse solution are explicit.  The intermediate arguments
hold over every additive commutative group; the counting statements use ZMod 2.
-/

namespace GorensteinGluing

open scoped BigOperators

/-- `LeafTree n` has `n` edges and `n+1` vertices. -/
inductive LeafTree : ℕ → Type
  | root : LeafTree 0
  | attach {n : ℕ} (tree : LeafTree n) (parent : Fin (n + 1)) : LeafTree (n + 1)

section Additive

variable {A : Type*} [AddCommGroup A]

/-- A load supported at one vertex. -/
def vertexLoad {n : ℕ} (p : Fin n) (z : A) (v : Fin n) : A :=
  if v = p then z else 0

@[simp] theorem sum_vertexLoad {n : ℕ} (p : Fin n) (z : A) :
    (∑ v : Fin n, vertexLoad p z v) = z := by
  classical
  simp [vertexLoad]

/-- Signed incidence: the new edge has plus sign at the new leaf, minus sign
at its parent. In characteristic two this is ordinary parity incidence. -/
def treeIncidence {n : ℕ} (T : LeafTree n) :
    (Fin n → A) → (Fin (n + 1) → A) :=
  match T with
  | .root => fun _ _ => 0
  | .attach U p => fun x =>
      Fin.cons (x 0)
        (fun v => treeIncidence U (Fin.tail x) v - vertexLoad p (x 0) v)

/-- Leaf elimination solves incidence equations whenever their sum is zero. -/
def treeSolve {n : ℕ} (T : LeafTree n) :
    (Fin (n + 1) → A) → (Fin n → A) :=
  match T with
  | .root => fun _ i => Fin.elim0 i
  | .attach U p => fun b =>
      Fin.cons (b 0)
        (treeSolve U (fun v => b v.succ + vertexLoad p (b 0) v))

/-- Every incidence vector sums to zero, over an arbitrary additive group. -/
theorem treeIncidence_sum {n : ℕ} (T : LeafTree n) (x : Fin n → A) :
    (∑ v : Fin (n + 1), treeIncidence T x v) = 0 := by
  induction T with
  | root => simp [treeIncidence]
  | @attach n U p ih =>
      rw [Fin.sum_univ_succ]
      change x 0 + (∑ v : Fin (n + 1),
        (treeIncidence U (Fin.tail x) v - vertexLoad p (x 0) v)) = 0
      rw [Finset.sum_sub_distrib, ih, sum_vertexLoad, zero_sub, add_neg_cancel]

/-- The incidence map of an actual tree is injective. -/
theorem treeIncidence_injective {n : ℕ} (T : LeafTree n) :
    Function.Injective (treeIncidence T : (Fin n → A) → (Fin (n + 1) → A)) := by
  induction T with
  | root =>
      intro x y _
      funext i
      exact Fin.elim0 i
  | @attach n U p ih =>
      intro x y h
      have hzero : x 0 = y 0 := by
        simpa [treeIncidence] using congrFun h 0
      have htail : treeIncidence U (Fin.tail x) = treeIncidence U (Fin.tail y) := by
        funext v
        have hv := congrFun h v.succ
        change treeIncidence U (Fin.tail x) v - vertexLoad p (x 0) v =
          treeIncidence U (Fin.tail y) v - vertexLoad p (y 0) v at hv
        rw [hzero] at hv
        simpa only [sub_add_cancel] using congrArg (· + vertexLoad p (y 0) v) hv
      have heq : Fin.tail x = Fin.tail y := ih htail
      funext i
      refine Fin.cases hzero (fun j => ?_) i
      exact congrFun heq j

/-- The explicit elimination solver is a right inverse on zero-sum vectors. -/
theorem treeIncidence_solve {n : ℕ} (T : LeafTree n) (b : Fin (n + 1) → A)
    (hb : (∑ v, b v) = 0) :
    treeIncidence T (treeSolve T b) = b := by
  induction T with
  | root =>
      funext v
      have hzero : b 0 = 0 := by simpa using hb
      have hv : v = 0 := by
        apply Fin.ext
        have hvLt := v.isLt
        change v.val = 0
        omega
      subst v
      simpa [treeIncidence, treeSolve] using hzero.symm
  | @attach n U p ih =>
      let residual : Fin (n + 1) → A :=
        fun v => b v.succ + vertexLoad p (b 0) v
      have hr : (∑ v, residual v) = 0 := by
        calc
          (∑ v, residual v) = (∑ v : Fin (n + 1), b v.succ) + b 0 := by
            simp [residual, Finset.sum_add_distrib]
          _ = 0 := by simpa [Fin.sum_univ_succ, add_comm] using hb
      have hi : treeIncidence U (treeSolve U residual) = residual := ih residual hr
      funext v
      refine Fin.cases ?_ (fun j => ?_) v
      · rfl
      · change treeIncidence U (treeSolve U residual) j - vertexLoad p (b 0) j = b j.succ
        rw [hi]
        simp [residual]

/-- Incidence image is exactly the zero-sum subgroup; no rank assumption. -/
theorem treeIncidence_image_iff {n : ℕ} (T : LeafTree n) (b : Fin (n + 1) → A) :
    (∃ x, treeIncidence T x = b) ↔ (∑ v, b v) = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact treeIncidence_sum T x
  · intro hb
    exact ⟨treeSolve T b, treeIncidence_solve T b hb⟩

/-- Total load from free ports attached to the vertices of the tree. -/
def freeLoad {n m : ℕ} (attachment : Fin m → Fin (n + 1))
    (y : Fin m → A) (v : Fin (n + 1)) : A :=
  ∑ j : Fin m, if v = attachment j then y j else 0

@[simp] theorem sum_freeLoad {n m : ℕ} (attachment : Fin m → Fin (n + 1))
    (y : Fin m → A) :
    (∑ v : Fin (n + 1), freeLoad attachment y v) = ∑ j : Fin m, y j := by
  classical
  unfold freeLoad
  rw [Finset.sum_comm]
  simp

/-- All internal-edge and free-port assignments meeting the specified biases. -/
def BoundarySolutions {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → A) :=
  { z : (Fin n → A) × (Fin m → A) //
    ∀ v, treeIncidence T z.1 v + freeLoad attachment z.2 v = bias v }

/-- The sole compatibility condition on free ports. -/
def FreeParity {n m : ℕ} (bias : Fin (n + 1) → A) :=
  { y : Fin m → A // (∑ j, y j) = ∑ v, bias v }

instance boundarySolutionsFintype [Fintype A] [DecidableEq A] {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → A) :
    Fintype (BoundarySolutions T attachment bias) := by
  unfold BoundarySolutions
  infer_instance

instance freeParityFintype [Fintype A] [DecidableEq A] {n m : ℕ}
    (bias : Fin (n + 1) → A) : Fintype (FreeParity (m := m) bias) := by
  unfold FreeParity
  infer_instance

/-- Sum conservation is necessary for a boundary assignment. -/
theorem boundary_sum {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → A)
    (x : Fin n → A) (y : Fin m → A)
    (h : ∀ v, treeIncidence T x v + freeLoad attachment y v = bias v) :
    (∑ j, y j) = ∑ v, bias v := by
  have hs : (∑ v, treeIncidence T x v) + (∑ v, freeLoad attachment y v) =
      ∑ v, bias v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => h v)
  simpa [treeIncidence_sum, sum_freeLoad] using hs

/-- Sum conservation is sufficient, with an explicit unique edge assignment. -/
theorem solveBoundary {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → A)
    (y : Fin m → A) (hy : (∑ j, y j) = ∑ v, bias v) :
    ∀ v, treeIncidence T
      (treeSolve T (fun w => bias w - freeLoad attachment y w)) v +
        freeLoad attachment y v = bias v := by
  have hs : (∑ v, (bias v - freeLoad attachment y v)) = 0 := by
    simp [Finset.sum_sub_distrib, sum_freeLoad, hy]
  intro v
  rw [treeIncidence_solve T _ hs]
  exact sub_add_cancel _ _

/-- Actual boundary solutions are in bijection with free-port vectors satisfying
one parity equation. The inverse is the tree leaf-elimination algorithm. -/
noncomputable def boundaryEquiv {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → A) :
    BoundarySolutions T attachment bias ≃ (FreeParity (m := m) bias) where
  toFun z := ⟨z.val.2, boundary_sum T attachment bias z.val.1 z.val.2 z.property⟩
  invFun y := ⟨(treeSolve T (fun v => bias v - freeLoad attachment y.val v), y.val),
    solveBoundary T attachment bias y.val y.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply treeIncidence_injective T
      funext v
      have hsum := (solveBoundary T attachment bias z.val.2
        (boundary_sum T attachment bias z.val.1 z.val.2 z.property) v).trans
          (z.property v).symm
      exact add_right_cancel hsum
    · rfl
  right_inv y := by
    apply Subtype.ext
    rfl

/-- Prescribing the sum of a nonempty vector leaves all but its first coordinate
free. This works over every additive commutative group. -/
noncomputable def sumFiberEquiv (m : ℕ) (c : A) :
    { y : Fin (m + 1) → A // (∑ j, y j) = c } ≃ (Fin m → A) where
  toFun y := Fin.tail y.val
  invFun z := ⟨Fin.cons (c - ∑ j, z j) z, by simp [Fin.sum_univ_succ]⟩
  left_inv y := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    have h : y.val 0 + ∑ j : Fin m, y.val j.succ = c := by
      simpa [Fin.sum_univ_succ] using y.property
    exact (eq_sub_iff_add_eq.mpr h).symm
  right_inv z := by simp

end Additive

/-- Signed incidence equals unoriented parity incidence over ZMod 2. -/
theorem bit_sub_eq_add : ∀ x y : ZMod 2, x - y = x + y := by decide

/-- A component with `m+1` free ports has exactly `2^m` parity assignments. -/
theorem boundary_card_succ {n : ℕ} (T : LeafTree n) (m : ℕ)
    (attachment : Fin (m + 1) → Fin (n + 1)) (bias : Fin (n + 1) → ZMod 2) :
    Fintype.card (BoundarySolutions T attachment bias) = 2 ^ m := by
  classical
  calc
    Fintype.card (BoundarySolutions T attachment bias) =
        Fintype.card (FreeParity (m := m + 1) bias) :=
      Fintype.card_congr (boundaryEquiv T attachment bias)
    _ = Fintype.card (Fin m → ZMod 2) :=
      Fintype.card_congr (sumFiberEquiv m (∑ v, bias v))
    _ = 2 ^ m := by simp

/-- A component with no free ports has one solution precisely when its total
fixed boundary bias is zero, and no solution otherwise. -/
theorem boundary_card_zero {n : ℕ} (T : LeafTree n)
    (attachment : Fin 0 → Fin (n + 1)) (bias : Fin (n + 1) → ZMod 2) :
    Fintype.card (BoundarySolutions T attachment bias) =
      if (∑ v, bias v) = 0 then 1 else 0 := by
  classical
  rw [Fintype.card_congr (boundaryEquiv T attachment bias)]
  by_cases h : (∑ v, bias v) = 0
  · rw [ite_eq_left h]
    let : Unique (FreeParity (m := 0) bias) := {
      default := ⟨fun i => Fin.elim0 i, by simpa using h.symm⟩
      uniq := fun y => Subtype.ext (funext (fun i => Fin.elim0 i))
    }
    exact Fintype.card_unique
  · rw [ite_eq_right h]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun y => h ?_⟩
    simpa using y.property.symm

/-- The familiar exponent `freePorts - 1`, with positivity made explicit. -/
theorem boundary_card_of_pos {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → ZMod 2)
    (hm : 0 < m) :
    Fintype.card (BoundarySolutions T attachment bias) = 2 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ m => simpa using boundary_card_succ T m attachment bias

/-- In a leafless matched component, counting all ports and the unique special
port on each five-block forces an even number of balanced boundary ports.
`pairedSpecial` counts matched special--special internal edges. -/
theorem leafless_balanced_boundary_even
    (four five internal boundary special pairedSpecial : ℕ)
    (hports : 4 * four + 5 * five = 2 * internal + boundary)
    (hspecial : five = 2 * pairedSpecial + special)
    (hsub : special ≤ boundary) :
    (boundary - special) % 2 = 0 := by
  omega

/-- Counts of ordinary and special fixed boundary ports. -/
def ordinaryBoundaryCount {m : ℕ} (special : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if special j then 0 else 1

def specialBoundaryCount {m : ℕ} (special : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if special j then 1 else 0

/-- A mismatched edge fixes bit zero on its special end, one on its ordinary end. -/
def fixedBoundaryBias {n m : ℕ} (attachment : Fin m → Fin (n + 1))
    (special : Fin m → Bool) : Fin (n + 1) → ZMod 2 :=
  freeLoad attachment (fun j => if special j then 0 else 1)

/-- Every fixed boundary port has exactly one of the two kinds. -/
theorem boundary_type_counts {m : ℕ} (special : Fin m → Bool) :
    specialBoundaryCount special + ordinaryBoundaryCount special = m := by
  unfold specialBoundaryCount ordinaryBoundaryCount
  rw [← Finset.sum_add_distrib]
  have hpoint : ∀ j : Fin m,
      (if special j then 1 else 0) + (if special j then 0 else 1) = (1 : ℕ) := by
    intro j
    cases special j <;> simp
  simp only [hpoint]
  simp

/-- The total actual vertex bias is the ordinary boundary count modulo two. -/
theorem sum_fixedBoundaryBias {n m : ℕ} (attachment : Fin m → Fin (n + 1))
    (special : Fin m → Bool) :
    (∑ v, fixedBoundaryBias attachment special v) =
      (ordinaryBoundaryCount special : ZMod 2) := by
  unfold fixedBoundaryBias
  rw [sum_freeLoad]
  unfold ordinaryBoundaryCount
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases special j <;> simp

/-- An even ordinary boundary count supplies the zero-sum compatibility condition. -/
theorem fixed_bias_zero_of_even {n m : ℕ} (attachment : Fin m → Fin (n + 1))
    (special : Fin m → Bool) (heven : ordinaryBoundaryCount special % 2 = 0) :
    (∑ v, fixedBoundaryBias attachment special v) = 0 := by
  rw [sum_fixedBoundaryBias]
  have heq : ordinaryBoundaryCount special = 2 * (ordinaryBoundaryCount special / 2) := by
    omega
  rw [heq, Nat.cast_mul]
  have htwo : (2 : ZMod 2) = 0 := by decide
  simp [htwo]

/-- Zero-free-port components satisfy the compatibility condition for their
actual prescribed bits. The hypotheses are port counts, not a rank or a
solvability assumption. -/
theorem leafless_fixed_bias_zero {n m : ℕ}
    (attachment : Fin m → Fin (n + 1)) (special : Fin m → Bool)
    (four five pairedSpecial : ℕ)
    (hports : 4 * four + 5 * five = 2 * n + m)
    (hspecial : five = 2 * pairedSpecial + specialBoundaryCount special) :
    (∑ v, fixedBoundaryBias attachment special v) = 0 := by
  have hc := boundary_type_counts special
  have hsub : specialBoundaryCount special ≤ m := by omega
  have ho : ordinaryBoundaryCount special = m - specialBoundaryCount special := by omega
  have hm := leafless_balanced_boundary_even four five n m
    (specialBoundaryCount special) pairedSpecial hports hspecial hsub
  apply fixed_bias_zero_of_even attachment special
  simpa [← ho] using hm

/-- An actual leafless component has exactly one compatible internal-edge assignment. -/
theorem leafless_boundary_card {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (special : Fin m → Bool)
    (four five pairedSpecial : ℕ)
    (hports : 4 * four + 5 * five = 2 * n + m)
    (hspecial : five = 2 * pairedSpecial + specialBoundaryCount special) :
    Fintype.card (BoundarySolutions T (fun i : Fin 0 => Fin.elim0 i)
      (fixedBoundaryBias attachment special)) = 1 := by
  rw [boundary_card_zero]
  rw [ite_eq_left (leafless_fixed_bias_zero attachment special four five pairedSpecial
    hports hspecial)]

/-- One formula covering both empty and nonempty free-port sets. -/
theorem boundary_card {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → ZMod 2) :
    Fintype.card (BoundarySolutions T attachment bias) =
      if m = 0 then (if (∑ v, bias v) = 0 then 1 else 0) else 2 ^ (m - 1) := by
  cases m with
  | zero => simpa using boundary_card_zero T attachment bias
  | succ m => simpa using boundary_card_succ T m attachment bias

/-- Removing one free bit from each nonempty component subtracts exactly the
number of such components, with no truncated subtraction ambiguity. -/
theorem free_count_decomposition {c : ℕ} (f : Fin c → ℕ) :
    (∑ i, (f i - 1)) + (Finset.univ.filter (fun i => 0 < f i)).card = ∑ i, f i := by
  have hs : ∀ s : Finset (Fin c),
      (∑ i ∈ s, (f i - 1)) + (s.filter (fun i => 0 < f i)).card = ∑ i ∈ s, f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
        by_cases hi : 0 < f i
        · simp only [Finset.sum_insert his, Finset.filter_insert, ite_eq_left hi]
          have hnot : i ∉ s.filter (fun j => 0 < f j) := by
            intro h
            exact his (Finset.mem_filter.mp h).1
          rw [Finset.card_insert_of_notMem hnot]
          omega
        · have hz : f i = 0 := by omega
          simpa [his, Finset.filter_insert, hi, hz] using ih
  simpa using hs Finset.univ

/-- Product of the actual solution spaces of all components. Empty-free-port
components contribute one once their derived fixed-bias parity is zero. -/
theorem forest_boundary_card (c : ℕ) (n f : Fin c → ℕ)
    (T : ∀ i, LeafTree (n i))
    (attachment : ∀ i, Fin (f i) → Fin (n i + 1))
    (bias : ∀ i, Fin (n i + 1) → ZMod 2)
    (hzero : ∀ i, f i = 0 → (∑ v, bias i v) = 0) :
    Fintype.card (∀ i, BoundarySolutions (T i) (attachment i) (bias i)) =
      2 ^ ((∑ i, f i) - (Finset.univ.filter (fun i => 0 < f i)).card) := by
  classical
  have hc : ∀ i, Fintype.card (BoundarySolutions (T i) (attachment i) (bias i)) =
      2 ^ (f i - 1) := by
    intro i
    rw [boundary_card]
    by_cases hf : f i = 0
    · simp [hf, hzero i hf]
    · simp [hf]
  have hprod : ∀ s : Finset (Fin c),
      (∏ i ∈ s, 2 ^ (f i - 1)) = 2 ^ (∑ i ∈ s, (f i - 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih => simp [his, ih, pow_add]
  have hexp : (∑ i, (f i - 1)) =
      (∑ i, f i) - (Finset.univ.filter (fun i => 0 < f i)).card := by
    have h := free_count_decomposition f
    omega
  calc
    Fintype.card (∀ i, BoundarySolutions (T i) (attachment i) (bias i)) =
        ∏ i, Fintype.card (BoundarySolutions (T i) (attachment i) (bias i)) := by
      simp only [Fintype.card_pi]
    _ = ∏ i, 2 ^ (f i - 1) := Finset.prod_congr rfl (fun i _ => hc i)
    _ = 2 ^ (∑ i, (f i - 1)) := by simpa using hprod Finset.univ
    _ = 2 ^ ((∑ i, f i) - (Finset.univ.filter (fun i => 0 < f i)).card) := by rw [hexp]

end GorensteinGluing
