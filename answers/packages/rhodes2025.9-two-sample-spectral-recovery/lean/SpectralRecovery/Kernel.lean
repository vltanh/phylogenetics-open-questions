import Mathlib

/-!
# Literal two-lineage epoch transitions

The state is the unnormalised probability that the two labelled lineages have
not coalesced and occupy the indicated ordered pair of population edges.
`survive` is the exact within-epoch killed transition. `push` applies an actual
finite vertex-routing kernel. Both the independent and correlated inheritance
kernels are explicit; no spectral-identifiability premise is used here.
-/

noncomputable section
open scoped BigOperators

namespace SpectralRecovery
namespace Kernel

variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev PairState (E : Type*) := E → E → ℝ
abbrev PairKernel (E : Type*) := E → E → E → E → ℝ

def Nonnegative (P : PairState E) : Prop := ∀ i j, 0 ≤ P i j

def Supported (S : Finset E) (P : PairState E) : Prop :=
  ∀ i j, i ∉ S ∨ j ∉ S → P i j = 0

def DiagonalPositive (S : Finset E) (P : PairState E) : Prop :=
  ∀ i ∈ S, 0 < P i i

def initial (h : E) : PairState E :=
  fun i j => if i = h ∧ j = h then 1 else 0

def mask (S : Finset E) (P : PairState E) : PairState E :=
  fun i j => if i ∈ S ∧ j ∈ S then P i j else 0

def survive (κ : E → ℝ) (t : ℝ) (P : PairState E) : PairState E :=
  fun i j => P i j * if i = j then Real.exp (-κ i * t) else 1

def push (P : PairState E) (K : PairKernel E) : PairState E :=
  fun u v => ∑ i : E, ∑ j : E, P i j * K i j u v

def epochDensity (κ : E → ℝ) (P : PairState E) (t : ℝ) : ℝ :=
  ∑ e : E, κ e * P e e * Real.exp (-κ e * t)

def leftMass (γ ρ : ℝ) : ℝ := γ ^ 2 + ρ * γ * (1 - γ)
def rightMass (γ ρ : ℝ) : ℝ := (1 - γ) ^ 2 + ρ * γ * (1 - γ)
def crossMass (γ ρ : ℝ) : ℝ := (1 - ρ) * γ * (1 - γ)

def splitJoint (l r : E) (γ ρ : ℝ) (u v : E) : ℝ :=
  if u = l ∧ v = l then leftMass γ ρ
  else if u = r ∧ v = r then rightMass γ ρ
  else if (u = l ∧ v = r) ∨ (u = r ∧ v = l) then crossMass γ ρ
  else 0

def splitRoute (c l r : E) (γ : ℝ) (i u : E) : ℝ :=
  if i = c then
    if u = l then γ else if u = r then 1 - γ else 0
  else if u = i then 1 else 0

def splitKernel (c l r : E) (γ ρ : ℝ) : PairKernel E :=
  fun i j u v => if i = c ∧ j = c then splitJoint l r γ ρ u v
    else splitRoute c l r γ i u * splitRoute c l r γ j v

def mergeRoute (C : Finset E) (p : E) (i u : E) : ℝ :=
  if i ∈ C then if u = p then 1 else 0
  else if u = i then 1 else 0

def mergeKernel (C : Finset E) (p : E) : PairKernel E :=
  fun i j u v => mergeRoute C p i u * mergeRoute C p j v

theorem initial_invariants (h : E) :
    Nonnegative (initial h) ∧ Supported {h} (initial h) ∧
      DiagonalPositive {h} (initial h) := by
  constructor
  · intro i j
    simp only [initial]
    split_ifs <;> norm_num
  constructor
  · intro i j hij
    rcases hij with hi | hj
    · simp only [Finset.mem_singleton] at hi
      simp [initial, hi]
    · simp only [Finset.mem_singleton] at hj
      simp [initial, hj]
  · intro i hi
    have hih : i = h := Finset.mem_singleton.mp hi
    subst i
    simp [initial]

theorem mask_supported (S : Finset E) (P : PairState E) : Supported S (mask S P) := by
  intro i j hij
  rcases hij with hi | hj
  · simp [mask, hi]
  · simp [mask, hj]

theorem mask_nonnegative (S : Finset E) (P : PairState E)
    (hP : Nonnegative P) : Nonnegative (mask S P) := by
  intro i j
  simp only [mask]
  split_ifs
  · exact hP i j
  · exact le_rfl

theorem mask_diagonal_positive (S : Finset E) (P : PairState E)
    (hP : DiagonalPositive S P) : DiagonalPositive S (mask S P) := by
  intro i hi
  simpa [mask, hi] using hP i hi

theorem mask_eq_of_supported (S : Finset E) (P : PairState E)
    (hP : Supported S P) : mask S P = P := by
  funext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [mask, hi, hj]
  · simp [mask, hi, hj, hP i j (Or.inr hj)]
  · simp [mask, hi, hj, hP i j (Or.inl hi)]
  · simp [mask, hi, hj, hP i j (Or.inl hi)]

theorem survive_nonnegative (κ : E → ℝ) (t : ℝ) (P : PairState E)
    (hP : Nonnegative P) : Nonnegative (survive κ t P) := by
  intro i j
  unfold survive
  apply mul_nonneg (hP i j)
  split_ifs
  · exact (Real.exp_pos _).le
  · norm_num

theorem survive_supported (S : Finset E) (κ : E → ℝ) (t : ℝ)
    (P : PairState E) (hP : Supported S P) : Supported S (survive κ t P) := by
  intro i j hij
  simp [survive, hP i j hij]

theorem survive_diagonal_positive (S : Finset E) (κ : E → ℝ) (t : ℝ)
    (P : PairState E) (hP : DiagonalPositive S P) :
    DiagonalPositive S (survive κ t P) := by
  intro i hi
  simpa [survive] using mul_pos (hP i hi) (Real.exp_pos (-κ i * t))

theorem survive_add (κ : E → ℝ) (s t : ℝ) (P : PairState E) :
    survive κ t (survive κ s P) = survive κ (s + t) P := by
  funext i j
  by_cases hij : i = j
  · simp only [survive, if_pos hij]
    rw [show -κ i * (s + t) = -κ i * s + -κ i * t by ring, Real.exp_add]
    ring
  · simp [survive, hij]

theorem diagonal_flow_derivative (κ p t : ℝ) :
    HasDerivAt (fun s : ℝ => p * Real.exp (-κ * s))
      (-(κ * p * Real.exp (-κ * t))) t := by
  convert (((hasDerivAt_id t).const_mul (-κ)).exp.const_mul p) using 1 <;> simp only [id_eq] <;> ring

theorem epoch_density_from_state (κ : E → ℝ) (P : PairState E) (t : ℝ) :
    epochDensity κ P t = ∑ e : E, κ e * survive κ t P e e := by
  unfold epochDensity
  apply Finset.sum_congr rfl
  intro e _
  simp [epochDensity, survive, mul_assoc]

theorem edge_amplitude_constant (κ p b s : ℝ) :
    κ * (p * Real.exp (-κ * s)) * Real.exp (κ * (b + s)) =
      κ * p * Real.exp (κ * b) := by
  rw [show κ * (b + s) = κ * b + κ * s by ring, Real.exp_add]
  have h : Real.exp (-κ * s) * Real.exp (κ * s) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    κ * (p * Real.exp (-κ * s)) * (Real.exp (κ * b) * Real.exp (κ * s)) =
        κ * p * Real.exp (κ * b) * (Real.exp (-κ * s) * Real.exp (κ * s)) := by ring
    _ = κ * p * Real.exp (κ * b) := by rw [h, mul_one]

theorem edge_amplitude_positive (κ p b : ℝ) (hκ : 0 < κ) (hp : 0 < p) :
    0 < κ * p * Real.exp (κ * b) :=
  mul_pos (mul_pos hκ hp) (Real.exp_pos _)

theorem absolute_density_term (κ p b t : ℝ) :
    κ * p * Real.exp (-κ * (t - b)) =
      (κ * p * Real.exp (κ * b)) * Real.exp (-κ * t) := by
  rw [show -κ * (t - b) = κ * b + -κ * t by ring, Real.exp_add]
  ring

theorem joint_normalized (γ ρ : ℝ) :
    leftMass γ ρ + rightMass γ ρ + 2 * crossMass γ ρ = 1 := by
  unfold leftMass rightMass crossMass
  ring

theorem joint_marginal (γ ρ : ℝ) :
    leftMass γ ρ + crossMass γ ρ = γ := by
  unfold leftMass crossMass
  ring

theorem joint_nonnegative (γ ρ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    0 ≤ leftMass γ ρ ∧ 0 ≤ rightMass γ ρ ∧ 0 ≤ crossMass γ ρ := by
  have hc : 0 ≤ 1 - γ := sub_nonneg.mpr hγ'
  have hr : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ'
  constructor
  · exact add_nonneg (sq_nonneg γ) (mul_nonneg (mul_nonneg hρ hγ) hc)
  constructor
  · exact add_nonneg (sq_nonneg (1 - γ)) (mul_nonneg (mul_nonneg hρ hγ) hc)
  · exact mul_nonneg (mul_nonneg hr hγ) hc

theorem joint_diagonals_positive (γ ρ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1)
    (hρ : 0 ≤ ρ) : 0 < leftMass γ ρ ∧ 0 < rightMass γ ρ := by
  have hc : 0 < 1 - γ := sub_pos.mpr hγ'
  have hcross : 0 ≤ ρ * γ * (1 - γ) :=
    mul_nonneg (mul_nonneg hρ hγ.le) hc.le
  constructor
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hγ) hcross
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) hcross

theorem split_joint_total (l r : E) (γ ρ : ℝ) (hlr : l ≠ r) :
    (∑ u : E, ∑ v : E, splitJoint l r γ ρ u v) = 1 := by
  have form : ∀ u v, splitJoint l r γ ρ u v =
      (if u = l then if v = l then leftMass γ ρ else 0 else 0) +
      (if u = r then if v = r then rightMass γ ρ else 0 else 0) +
      (if u = l then if v = r then crossMass γ ρ else 0 else 0) +
      (if u = r then if v = l then crossMass γ ρ else 0 else 0) := by
    intro u v
    by_cases hul : u = l <;> by_cases hur : u = r <;>
      by_cases hvl : v = l <;> by_cases hvr : v = r <;>
      simp_all [splitJoint]
  simp_rw [form]
  simp only [Finset.sum_add_distrib]
  simp <;> nlinarith [joint_normalized γ ρ]

theorem split_route_total (c l r i : E) (γ : ℝ) (hlr : l ≠ r) :
    (∑ u : E, splitRoute c l r γ i u) = 1 := by
  by_cases hic : i = c
  · have form : ∀ u, (if u = l then γ else if u = r then 1 - γ else 0) =
        (if u = l then γ else 0) + (if u = r then 1 - γ else 0) := by
      intro u
      by_cases hul : u = l <;> by_cases hur : u = r <;> simp_all
    simp only [splitRoute, if_pos hic]
    simp_rw [form, Finset.sum_add_distrib]
    simp <;> ring
  · simp [splitRoute, hic]

theorem split_kernel_total (c l r i j : E) (γ ρ : ℝ) (hlr : l ≠ r) :
    (∑ u : E, ∑ v : E, splitKernel c l r γ ρ i j u v) = 1 := by
  by_cases hc : i = c ∧ j = c
  · simpa [splitKernel, hc] using split_joint_total l r γ ρ hlr
  · simp only [splitKernel, if_neg hc]
    simp_rw [← Finset.mul_sum, split_route_total c l r j γ hlr, mul_one]
    exact split_route_total c l r i γ hlr

theorem merge_route_total (C : Finset E) (p i : E) :
    (∑ u : E, mergeRoute C p i u) = 1 := by
  by_cases hi : i ∈ C <;> simp [mergeRoute, hi]

theorem merge_kernel_total (C : Finset E) (p i j : E) :
    (∑ u : E, ∑ v : E, mergeKernel C p i j u v) = 1 := by
  simp only [mergeKernel]
  simp_rw [← Finset.mul_sum, merge_route_total C p j, mul_one]
  exact merge_route_total C p i

theorem split_kernel_nonnegative (c l r : E) (γ ρ : ℝ)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    ∀ i j u v, 0 ≤ splitKernel c l r γ ρ i j u v := by
  have hj := joint_nonnegative γ ρ hγ hγ' hρ hρ'
  have route : ∀ i u, 0 ≤ splitRoute c l r γ i u := by
    intro i u
    unfold splitRoute
    split_ifs <;> first | exact hγ | exact sub_nonneg.mpr hγ' | norm_num
  intro i j u v
  unfold splitKernel
  split_ifs
  · unfold splitJoint
    split_ifs <;> first | exact hj.1 | exact hj.2.1 | exact hj.2.2 | norm_num
  · exact mul_nonneg (route i u) (route j v)

theorem merge_kernel_nonnegative (C : Finset E) (p : E) :
    ∀ i j u v, 0 ≤ mergeKernel C p i j u v := by
  intro i j u v
  unfold mergeKernel mergeRoute
  split_ifs <;> norm_num

theorem split_route_supported (S : Finset E) (c l r i u : E) (γ : ℝ)
    (hi : i ∈ S) (hu : u ∉ (S \ {c}) ∪ {l, r}) :
    splitRoute c l r γ i u = 0 := by
  have hul : u ≠ l := by intro h; subst u; exact hu (by simp)
  have hur : u ≠ r := by intro h; subst u; exact hu (by simp)
  by_cases hic : i = c
  · simp [splitRoute, hic, hul, hur]
  · have hui : u ≠ i := by
      intro h
      subst u
      apply hu
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hi, by simpa using hic⟩))
    simp [splitRoute, hic, hui]

theorem split_kernel_supported (S : Finset E) (c l r : E) (γ ρ : ℝ)
    (i j u v : E) (hi : i ∈ S) (hj : j ∈ S)
    (huv : u ∉ (S \ {c}) ∪ {l, r} ∨ v ∉ (S \ {c}) ∪ {l, r}) :
    splitKernel c l r γ ρ i j u v = 0 := by
  rcases huv with hu | hv
  · have hul : u ≠ l := by intro h; subst u; exact hu (by simp)
    have hur : u ≠ r := by intro h; subst u; exact hu (by simp)
    simp [splitKernel, splitJoint, hul, hur,
      split_route_supported S c l r i u γ hi hu]
  · have hvl : v ≠ l := by intro h; subst v; exact hv (by simp)
    have hvr : v ≠ r := by intro h; subst v; exact hv (by simp)
    simp [splitKernel, splitJoint, hvl, hvr,
      split_route_supported S c l r j v γ hj hv]

theorem merge_route_supported (S C : Finset E) (p i u : E)
    (hi : i ∈ S) (hu : u ∉ (S \ C) ∪ {p}) :
    mergeRoute C p i u = 0 := by
  have hup : u ≠ p := by intro h; subst u; exact hu (by simp)
  by_cases hiC : i ∈ C
  · simp [mergeRoute, hiC, hup]
  · have hui : u ≠ i := by
      intro h
      subst u
      exact hu (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hi, hiC⟩)))
    simp [mergeRoute, hiC, hui]

theorem merge_kernel_supported (S C : Finset E) (p i j u v : E)
    (hi : i ∈ S) (hj : j ∈ S) (huv : u ∉ (S \ C) ∪ {p} ∨ v ∉ (S \ C) ∪ {p}) :
    mergeKernel C p i j u v = 0 := by
  rcases huv with hu | hv
  · simp [mergeKernel, merge_route_supported S C p i u hi hu]
  · simp [mergeKernel, merge_route_supported S C p j v hj hv]

theorem push_supported (S T : Finset E) (P : PairState E) (K : PairKernel E)
    (hP : Supported S P)
    (hK : ∀ i ∈ S, ∀ j ∈ S, ∀ u v, u ∉ T ∨ v ∉ T → K i j u v = 0) :
    Supported T (push P K) := by
  intro u v huv
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [hK i hi j hj u v huv, mul_zero]
    · rw [hP i j (Or.inr hj), zero_mul]
  · rw [hP i j (Or.inl hi), zero_mul]

/-- The finite representation's mask loses no probability: the raw hybrid
kernel already has exactly the required output support. -/
theorem split_mask_is_identity (S : Finset E) (P : PairState E)
    (c l r : E) (γ ρ : ℝ) (hP : Supported S P) :
    mask ((S \ {c}) ∪ {l, r}) (push P (splitKernel c l r γ ρ)) =
      push P (splitKernel c l r γ ρ) := by
  apply mask_eq_of_supported
  exact push_supported S _ P _ hP
    (fun i hi j hj u v huv => split_kernel_supported S c l r γ ρ i j u v hi hj huv)

theorem merge_mask_is_identity (S C : Finset E) (P : PairState E)
    (p : E) (hP : Supported S P) :
    mask ((S \ C) ∪ {p}) (push P (mergeKernel C p)) = push P (mergeKernel C p) := by
  apply mask_eq_of_supported
  exact push_supported S _ P _ hP
    (fun i hi j hj u v huv => merge_kernel_supported S C p i j u v hi hj huv)

theorem push_nonnegative (P : PairState E) (K : PairKernel E)
    (hP : Nonnegative P) (hK : ∀ i j u v, 0 ≤ K i j u v) :
    Nonnegative (push P K) := by
  intro u v
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (hP i j) (hK i j u v)

theorem push_positive_from_diagonal (P : PairState E) (K : PairKernel E)
    (hP : Nonnegative P) (hK : ∀ i j u v, 0 ≤ K i j u v)
    (e u : E) (he : 0 < P e e) (heu : 0 < K e e u u) :
    0 < push P K u u := by
  have hterm : 0 < P e e * K e e u u := mul_pos he heu
  have hinner : P e e * K e e u u ≤ ∑ j : E, P e j * K e j u u :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hP e j) (hK e j u u)) (Finset.mem_univ e)
  have houter : (∑ j : E, P e j * K e j u u) ≤ push P K u u := by
    unfold push
    exact Finset.single_le_sum (f := fun i => ∑ j : E, P i j * K i j u u)
      (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hK i j u u))
      (Finset.mem_univ e)
  exact lt_of_lt_of_le hterm (hinner.trans houter)

theorem merge_positive (S C : Finset E) (p : E) (P : PairState E)
    (hP : Nonnegative P) (hd : DiagonalPositive S P)
    (hC : C.Nonempty) (hCS : C ⊆ S) :
    DiagonalPositive ((S \ C) ∪ {p}) (push P (mergeKernel C p)) := by
  intro u hu
  rcases Finset.mem_union.mp hu with hu | hu
  · rcases Finset.mem_sdiff.mp hu with ⟨huS, huC⟩
    apply push_positive_from_diagonal P (mergeKernel C p) hP
      (merge_kernel_nonnegative C p) u u (hd u huS)
    simp [mergeKernel, mergeRoute, huC]
  · have hup : u = p := Finset.mem_singleton.mp hu
    subst u
    obtain ⟨e, he⟩ := hC
    apply push_positive_from_diagonal P (mergeKernel C p) hP
      (merge_kernel_nonnegative C p) e p (hd e (hCS he))
    simp [mergeKernel, mergeRoute, he]

theorem split_positive (S : Finset E) (c l r : E) (P : PairState E)
    (γ ρ : ℝ) (hP : Nonnegative P) (hd : DiagonalPositive S P)
    (hc : c ∈ S) (hlr : l ≠ r) (hγ : 0 < γ) (hγ' : γ < 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    DiagonalPositive ((S \ {c}) ∪ {l, r}) (push P (splitKernel c l r γ ρ)) := by
  have hK := split_kernel_nonnegative c l r γ ρ hγ.le hγ'.le hρ hρ'
  have hj := joint_diagonals_positive γ ρ hγ hγ' hρ
  intro u hu
  rcases Finset.mem_union.mp hu with hu | hu
  · rcases Finset.mem_sdiff.mp hu with ⟨huS, huc⟩
    have huc' : u ≠ c := by simpa using huc
    apply push_positive_from_diagonal P _ hP hK u u (hd u huS)
    simp [splitKernel, splitRoute, huc']
  · rcases Finset.mem_insert.mp hu with hul | hur
    · subst u
      apply push_positive_from_diagonal P _ hP hK c l (hd c hc)
      simpa [splitKernel, splitJoint] using hj.1
    · have hur' : u = r := Finset.mem_singleton.mp hur
      subst u
      apply push_positive_from_diagonal P _ hP hK c r (hd c hc)
      simpa [splitKernel, splitJoint, Ne.symm hlr] using hj.2

private theorem pair_single_sum (a : E) (v : ℝ) :
    (∑ i : E, ∑ j : E, if i = a ∧ j = a then v else 0) = v := by
  have inner (i : E) : (∑ j : E, if i = a ∧ j = a then v else 0) =
      if i = a then v else 0 := by
    by_cases h : i = a
    · subst i
      simp
    · simp [h]
  simp_rw [inner]
  simp

theorem split_left_diagonal (P : PairState E) (c l r : E) (γ ρ : ℝ)
    (hcl : c ≠ l) (hlr : l ≠ r)
    (hrow : ∀ j, P l j = 0) (hcol : ∀ i, P i l = 0) :
    push P (splitKernel c l r γ ρ) l l = P c c * leftMass γ ρ := by
  have term : ∀ i j, P i j * splitKernel c l r γ ρ i j l l =
      if i = c ∧ j = c then P c c * leftMass γ ρ else 0 := by
    intro i j
    by_cases hic : i = c
    · subst i
      by_cases hjc : j = c
      · subst j
        simp [splitKernel, splitJoint]
      · by_cases hjl : j = l
        · subst j
          simp [hcol, splitKernel, hjc]
        · simp [splitKernel, splitRoute, hjc, hjl, Ne.symm hjl]
    · by_cases hil : i = l
      · subst i
        simp [hrow, splitKernel, hic]
      · simp [splitKernel, splitRoute, hic, hil, Ne.symm hil]
  simp_rw [push, term]
  exact pair_single_sum _ _

theorem split_right_diagonal (P : PairState E) (c l r : E) (γ ρ : ℝ)
    (hcr : c ≠ r) (hlr : l ≠ r)
    (hrow : ∀ j, P r j = 0) (hcol : ∀ i, P i r = 0) :
    push P (splitKernel c l r γ ρ) r r = P c c * rightMass γ ρ := by
  have term : ∀ i j, P i j * splitKernel c l r γ ρ i j r r =
      if i = c ∧ j = c then P c c * rightMass γ ρ else 0 := by
    intro i j
    by_cases hic : i = c
    · subst i
      by_cases hjc : j = c
      · subst j
        simp [splitKernel, splitJoint, Ne.symm hlr]
      · by_cases hjr : j = r
        · subst j
          simp [hcol, splitKernel, hjc]
        · simp [splitKernel, splitRoute, hjc, hjr, Ne.symm hjr, Ne.symm hlr]
    · by_cases hir : i = r
      · subst i
        simp [hrow, splitKernel, hic]
      · simp [splitKernel, splitRoute, hic, hir, Ne.symm hir]
  simp_rw [push, term]
  exact pair_single_sum _ _

/-- A population edge that does not meet a hybrid event retains its exact
diagonal probability mass through that event. -/
theorem split_untouched_diagonal (P : PairState E) (c l r e : E) (γ ρ : ℝ)
    (hec : e ≠ c) (hel : e ≠ l) (her : e ≠ r) :
    push P (splitKernel c l r γ ρ) e e = P e e := by
  have term : ∀ i j, P i j * splitKernel c l r γ ρ i j e e =
      if i = e ∧ j = e then P e e else 0 := by
    intro i j
    by_cases hic : i = c <;> by_cases hjc : j = c <;>
      by_cases hie : i = e <;> by_cases hje : j = e <;>
      simp_all [splitKernel, splitJoint, splitRoute] <;> grind
  simp_rw [push, term]
  exact pair_single_sum _ _

/-- A population edge that does not meet a tree vertex retains its exact
diagonal probability mass through that event. -/
theorem merge_untouched_diagonal (P : PairState E) (C : Finset E) (p e : E)
    (heC : e ∉ C) (hep : e ≠ p) :
    push P (mergeKernel C p) e e = P e e := by
  have term : ∀ i j, P i j * mergeKernel C p i j e e =
      if i = e ∧ j = e then P e e else 0 := by
    intro i j
    by_cases hiC : i ∈ C <;> by_cases hjC : j ∈ C <;>
      by_cases hie : i = e <;> by_cases hje : j = e <;>
      simp_all [mergeKernel, mergeRoute] <;> grind
  simp_rw [push, term]
  exact pair_single_sum _ _

/-- A chronological ancestral population network, expressed by its actual
backward events. A join may have one child after restriction to ancestors of
one sampled taxon; binary full networks have at most two children at a join.
Parent labels are fresh relative to the active set. This invariant theorem
also applies to more general finite event sequences; the single-lifetime
records and `History.Persists` certificates enforce the edge lifetimes used
in the reconstruction theorem. -/
inductive Evolved (κ : E → ℝ) (h : E) : Finset E → PairState E → Prop
  | seed : Evolved κ h {h} (initial h)
  | flow (S : Finset E) (P : PairState E) (t : ℝ)
      (prev : Evolved κ h S P) (ht : 0 < t) :
      Evolved κ h S (survive κ t P)
  | join (S C : Finset E) (P : PairState E) (p : E)
      (prev : Evolved κ h S P) (hC : C.Nonempty) (hCS : C ⊆ S)
      (hp : p ∉ S) :
      Evolved κ h ((S \ C) ∪ {p})
        (mask ((S \ C) ∪ {p}) (push P (mergeKernel C p)))
  | branch (S : Finset E) (P : PairState E) (c l r : E) (γ ρ : ℝ)
      (prev : Evolved κ h S P) (hc : c ∈ S) (hl : l ∉ S) (hr : r ∉ S)
      (hlr : l ≠ r) (hγ : 0 < γ) (hγ' : γ < 1)
      (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
      Evolved κ h ((S \ {c}) ∪ {l, r})
        (mask ((S \ {c}) ∪ {l, r}) (push P (splitKernel c l r γ ρ)))

/-- Every active ancestral population is visited by two uncoalesced lineages
with positive probability, at every finite stage of the literal process. -/
theorem evolved_invariants (κ : E → ℝ) (h : E) (S : Finset E)
    (P : PairState E) (hrun : Evolved κ h S P) :
    Nonnegative P ∧ Supported S P ∧ DiagonalPositive S P := by
  induction hrun with
  | seed => exact initial_invariants h
  | flow S P t prev ht ih =>
      exact ⟨survive_nonnegative κ t P ih.1,
        survive_supported S κ t P ih.2.1,
        survive_diagonal_positive S κ t P ih.2.2⟩
  | join S C P p prev hC hCS hp ih =>
      exact ⟨mask_nonnegative _ _
          (push_nonnegative P _ ih.1 (merge_kernel_nonnegative C p)),
        mask_supported _ _,
        mask_diagonal_positive _ _ (merge_positive S C p P ih.1 ih.2.2 hC hCS)⟩
  | branch S P c l r γ ρ prev hc hl hr hlr hγ hγ' hρ hρ' ih =>
      exact ⟨mask_nonnegative _ _
          (push_nonnegative P _ ih.1
            (split_kernel_nonnegative c l r γ ρ hγ.le hγ'.le hρ hρ')),
        mask_supported _ _,
        mask_diagonal_positive _ _
          (split_positive S c l r P γ ρ ih.1 ih.2.2 hc hlr hγ hγ' hρ hρ')⟩

theorem evolved_amplitude_positive (κ : E → ℝ) (h : E) (S : Finset E)
    (P : PairState E) (hrun : Evolved κ h S P) (e : E) (he : e ∈ S)
    (hκ : 0 < κ e) (b : ℝ) :
    0 < κ e * P e e * Real.exp (κ e * b) :=
  edge_amplitude_positive (κ e) (P e e) b hκ
    ((evolved_invariants κ h S P hrun).2.2 e he)

/-- At a literal fresh hybrid event the two new diagonal masses are exactly
the pair-inheritance factors, not free input coefficients. -/
theorem evolved_hybrid_diagonals (κ : E → ℝ) (h : E) (S : Finset E)
    (P : PairState E) (hrun : Evolved κ h S P)
    (c l r : E) (γ ρ : ℝ) (hc : c ∈ S) (hl : l ∉ S) (hr : r ∉ S)
    (hlr : l ≠ r) :
    push P (splitKernel c l r γ ρ) l l = P c c * leftMass γ ρ ∧
    push P (splitKernel c l r γ ρ) r r = P c c * rightMass γ ρ := by
  have hs := (evolved_invariants κ h S P hrun).2.1
  have hcl : c ≠ l := by intro hcl; exact hl (hcl ▸ hc)
  have hcr : c ≠ r := by intro hcr; exact hr (hcr ▸ hc)
  exact ⟨split_left_diagonal P c l r γ ρ hcl hlr
      (fun j => hs l j (Or.inl hl)) (fun i => hs i l (Or.inr hl)),
    split_right_diagonal P c l r γ ρ hcr hlr
      (fun j => hs r j (Or.inl hr)) (fun i => hs i r (Or.inr hr))⟩

end Kernel
end SpectralRecovery
