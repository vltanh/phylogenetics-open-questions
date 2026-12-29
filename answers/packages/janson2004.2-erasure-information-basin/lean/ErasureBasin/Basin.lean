import ErasureBasin.Erasure

noncomputable section
open scoped BigOperators

namespace ErasureBasin

variable {I X : Type*} [Fintype I] [Fintype X]

theorem power_one_add_le (x : ℝ) (hx : 0 ≤ x) (b : ℕ) :
    (1+x)^b ≤ 1+(b:ℝ)*x*(1+x)^(b-1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hb : (1:ℝ) ≤ (1+x)^b := one_le_pow₀ (by linarith)
    have hid : (b:ℝ)*x*(1+x)^(b-1)*(1+x) = (b:ℝ)*x*(1+x)^b := by
      cases b with
      | zero => simp
      | succ b => simp only [Nat.add_sub_cancel, pow_succ]; ring
    calc
      (1+x)^(b+1) = (1+x)^b*(1+x) := pow_succ _ _
      _ ≤ (1+(b:ℝ)*x*(1+x)^(b-1))*(1+x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1+x+(b:ℝ)*x*(1+x)^b := by nlinarith [hid]
      _ ≤ 1+((b+1:ℕ):ℝ)*x*(1+x)^((b+1)-1) := by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        nlinarith [mul_le_mul_of_nonneg_left hb hx]

theorem one_step_bound {π : Prior I} {L r δ : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L*π.weight i) (hr0 : 0 ≤ r)
    (M : StationaryKernel π) (hr : EnergyContraction π M.value r)
    (E : Experiment π X) (b : ℕ) (hδ : information E ≤ δ) :
    information (tensorPower (alongEdge M E) b) ≤
      (b:ℝ)*r*(1+tensorConstant L*r*δ)^(b-1)*information E := by
  let C := tensorConstant L
  let D := information E
  have hC : 0 < C := by dsimp [C, tensorConstant]; nlinarith
  have hD : 0 ≤ D := information_nonneg E
  have hd : 0 ≤ information (alongEdge M E) := information_nonneg _
  have he := edge_contraction M hr E
  have hfac := tensorPower_factor hL hbound (alongEdge M E) b
  have hbase : 0 ≤ 1+C*information (alongEdge M E) := by positivity
  have hbase' : 1+C*information (alongEdge M E) ≤ 1+C*r*D := by
    nlinarith [mul_le_mul_of_nonneg_left he hC.le]
  have hpow := pow_le_pow_left₀ hbase hbase' b
  have hbin := power_one_add_le (C*r*D) (by positivity) b
  have hmono : (1+C*r*D)^(b-1) ≤ (1+C*r*δ)^(b-1) := by
    apply pow_le_pow_left₀ (by positivity)
    have h := mul_le_mul_of_nonneg_left hδ (mul_nonneg hC.le hr0)
    dsimp [D, C] at *
    linarith
  have hcoef : 0 ≤ (b:ℝ)*(C*r*D) := by positivity
  have hmonomul := mul_le_mul_of_nonneg_left hmono hcoef
  change 1+C*information (tensorPower (alongEdge M E) b) ≤ _ at hfac
  have hfinal : C*information (tensorPower (alongEdge M E) b) ≤
      C*((b:ℝ)*r*(1+C*r*δ)^(b-1)*D) := by
    nlinarith
  exact le_of_mul_le_mul_left hfinal hC

def TreeObs (X : Type*) (b : ℕ) : ℕ → Type _
  | 0 => X
  | n+1 => PowerObs (TreeObs X b n) b

instance treeObsFintype (X : Type*) [Fintype X] (b : ℕ) :
    (n : ℕ) → Fintype (TreeObs X b n)
  | 0 => inferInstanceAs (Fintype X)
  | n+1 => @powerObsFintype (TreeObs X b n) (treeObsFintype X b n) b

/-- The actual finite broadcasting experiment: one Markov step on every child edge,
followed by conditionally independent child observations. -/
def treeExperiment {π : Prior I} (M : StationaryKernel π) (b : ℕ)
    (E : Experiment π X) : (n : ℕ) → Experiment π (TreeObs X b n)
  | 0 => E
  | n+1 => tensorPower (alongEdge M (treeExperiment M b E n)) b

/-- A finite, directly checkable small-information basin. -/
theorem tree_information_bound {π : Prior I} {L r δ γ : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L*π.weight i) (hr0 : 0 ≤ r)
    (M : StationaryKernel π) (hr : EnergyContraction π M.value r)
    (b : ℕ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hbasin : (b:ℝ)*r*(1+tensorConstant L*r*δ)^(b-1) ≤ γ)
    (E : Experiment π X) (hstart : information E ≤ δ) (n : ℕ) :
    information (treeExperiment M b E n) ≤ γ^n * information E ∧
    information (treeExperiment M b E n) ≤ δ := by
  induction n with
  | zero =>
    refine ⟨?_, hstart⟩
    rw [pow_zero, one_mul]
    exact le_refl (information E)
  | succ n ih =>
    have hDn : 0 ≤ information (treeExperiment M b E n) := information_nonneg _
    have hs := one_step_bound hL hbound hr0 M hr (treeExperiment M b E n) b ih.2
    have hstep : information (treeExperiment M b E (n+1)) ≤
        γ*information (treeExperiment M b E n) := by
      exact le_trans hs (mul_le_mul_of_nonneg_right hbasin hDn)
    constructor
    · calc
        _ ≤ γ*information (treeExperiment M b E n) := hstep
        _ ≤ γ*(γ^n*information E) := mul_le_mul_of_nonneg_left ih.1 hγ0
        _ = γ^(n+1)*information E := by rw [pow_succ]; ring
    · calc
        _ ≤ γ*information (treeExperiment M b E n) := hstep
        _ ≤ information (treeExperiment M b E n) := by
          simpa using mul_le_mul_of_nonneg_right hγ1 hDn
        _ ≤ δ := ih.2

theorem tree_pairwise_bound {π : Prior I} {L r δ γ : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L*π.weight i) (hr0 : 0 ≤ r)
    (M : StationaryKernel π) (hr : EnergyContraction π M.value r)
    (b : ℕ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hbasin : (b:ℝ)*r*(1+tensorConstant L*r*δ)^(b-1) ≤ γ)
    (E : Experiment π X) (hstart : information E ≤ δ) (n : ℕ) (i j : I) :
    (pairTV (treeExperiment M b E n) i j)^2 ≤ L*γ^n*information E := by
  have hLn : 0 ≤ L := by linarith
  calc
    _ ≤ L*information (treeExperiment M b E n) :=
      pairTV_square_le hLn hbound _ i j
    _ ≤ L*(γ^n*information E) := mul_le_mul_of_nonneg_left
      (tree_information_bound hL hbound hr0 M hr b hγ0 hγ1 hbasin E hstart n).1 hLn
    _ = L*γ^n*information E := by ring

/-- Explicit erasure version, with retention probability `t`. -/
theorem erasure_broadcast_bound {π : Prior I} {L r δ γ t : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L*π.weight i) (hr0 : 0 ≤ r)
    (M : StationaryKernel π) (hr : EnergyContraction π M.value r)
    (b : ℕ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbasin : (b:ℝ)*r*(1+tensorConstant L*r*δ)^(b-1) ≤ γ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hstart : t*((Fintype.card I:ℝ)-1) ≤ δ)
    (n : ℕ) (i j : I) :
    information (treeExperiment M b (erasureExperiment π t ht0 ht1) n) ≤
      γ^n*t*((Fintype.card I:ℝ)-1) ∧
    (pairTV (treeExperiment M b (erasureExperiment π t ht0 ht1) n) i j)^2 ≤
      L*γ^n*t*((Fintype.card I:ℝ)-1) := by
  have hs : information (erasureExperiment π t ht0 ht1) ≤ δ := by
    rw [information_erasure]
    exact hstart
  have h1 := (tree_information_bound hL hbound hr0 M hr b hγ0 hγ1.le hbasin
    (erasureExperiment π t ht0 ht1) hs n).1
  have h2 := tree_pairwise_bound hL hbound hr0 M hr b hγ0 hγ1.le hbasin
    (erasureExperiment π t ht0 ht1) hs n i j
  rw [information_erasure] at h1 h2
  constructor
  · simpa [mul_assoc] using h1
  · simpa [mul_assoc] using h2

end ErasureBasin
