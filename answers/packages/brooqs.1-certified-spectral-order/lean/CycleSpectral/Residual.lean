module

public import CycleSpectral.Integral
public import CycleSpectral.Extrema

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

namespace Audit

open Brooqs Z

def M : ℕ := 100000000000000000000
def R : ℕ := 1000000
def err : ℕ := 10000000

def energy (d : ℕ) (v : Table) (k : ℕ) :=
  zsum d fun i => prod (v k i) (v k i)

def residual (d : ℕ) (v : Table) (k t : ℕ) :=
  zsum d fun i =>
    let r := minus (times M (lap d v k i)) (times (Nat.mul (den d) t) (v k i))
    prod r r

def checkRes (d : ℕ) (v : Table) (k t : ℕ) :=
  Nat.ble (absN (minus (energy d v k) (Z.mk (Nat.mul M M) 0))) (Nat.mul M R) &&
  Nat.ble (absN (residual d v k t)) (Nat.pow (Nat.mul (Nat.mul M (den d)) R) 2)

variable {d : ℕ}

def Close (v : Table) (k : ℕ) (u : Fin d → ℝ) :=
    ∀ i, |(M : ℝ) * u i - (v k i.val).val| ≤ err

lemma energy_val (d : ℕ) (v : Table) (k : ℕ) :
    (energy d v k).val = vec d v k ⬝ᵥ vec d v k := by
  simp only [energy,zsum_val,prod_val,vec,dotProduct]

lemma residual_val (d : ℕ) (v : Table) (k t : ℕ) :
    (residual d v k t).val =
      ((M:ℝ) * den d)^2 * ((laplacian (pop d) *ᵥ vec d v k -
        ((t : ℝ)/M) • vec d v k) ⬝ᵥ
        (laplacian (pop d) *ᵥ vec d v k - ((t : ℝ)/M) • vec d v k)) := by
  rw [residual,zsum_val,dotProduct,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [prod_val,minus_val,times_val,lap_val,Nat.mul_eq,Nat.cast_mul,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  generalize (laplacian (pop d) *ᵥ vec d v k) i = x
  unfold vec M
  push_cast
  ring

lemma res_spec {v : Table} {k t : ℕ} (h : checkRes d v k t = true) :
    |vec d v k ⬝ᵥ vec d v k - (M : ℝ)^2| ≤ (M:ℝ) * R ∧
    (laplacian (pop d) *ᵥ vec d v k - ((t : ℝ)/M) • vec d v k) ⬝ᵥ
        (laplacian (pop d) *ᵥ vec d v k - ((t : ℝ)/M) • vec d v k) ≤ (R:ℝ)^2 := by
  simp only [checkRes,Bool.and_eq_true,Nat.ble_eq,← Nat.cast_le (α := ℝ),absN_val,
    minus_val,energy_val,residual_val,Nat.pow_eq,Nat.mul_eq,Nat.cast_mul,Nat.cast_pow] at h
  constructor
  · have ht : (Z.mk (M*M) 0).val = (M:ℝ)^2 := by simp [Z.val,sq]
    simpa only [ht] using h.1
  have hm : 0 < ((M:ℝ) * den d)^2 := by
    have := den_pos d
    unfold M
    positivity
  apply le_of_mul_le_mul_left _ hm
  exact (le_abs_self _).trans (h.2.trans_eq (by ring))

lemma axis {u x : Fin d → ℝ} {v : Table} {k : ℕ} (hvec : x = vec d v k)
    (hu : u ⬝ᵥ u = 1)
    (hx : |x ⬝ᵥ x - (M : ℝ)^2| ≤ (M:ℝ) * R)
    (ha : x ⬝ᵥ x = (u ⬝ᵥ x)^2 + (x - (u ⬝ᵥ x) • u) ⬝ᵥ (x - (u ⬝ᵥ x) • u))
    (hr : (x - (u ⬝ᵥ x) • u) ⬝ᵥ (x - (u ⬝ᵥ x) • u) ≤ (R:ℝ)^2) :
    ∃ r : ℝ, r*r = 1 ∧ Close v k (r • u) := by
  have ht : |abs (u ⬝ᵥ x) - (M:ℝ)| ≤ 2*R := by
    have he := sq_abs (u ⬝ᵥ x)
    have hp := abs_nonneg (u ⬝ᵥ x)
    have hn := dot_pos_zero (x - (u ⬝ᵥ x) • u)
    have h := abs_le.mp hx
    unfold M R at *
    push_cast at *
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨r,hs,he⟩ : ∃ r : ℝ, r*r = 1 ∧ r*|u ⬝ᵥ x| = u ⬝ᵥ x := by
    rcases le_total 0 (u ⬝ᵥ x) with h|h
    · exact ⟨1,by norm_num,by rw [abs_of_nonneg h,one_mul]⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos h];ring⟩
  refine ⟨r,hs,fun i => ?_⟩
  have h1 : |x i - (u ⬝ᵥ x) * u i| ≤ R :=
    abs_le_of_sq_le_sq ((entry_sq_le _ i).trans hr) (by positivity)
  have h2 : |r * u i| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq r,hs,one_mul,one_pow]
    exact (entry_sq_le _ _).trans hu.le
  have h3 := mul_le_mul ht h2 (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_one] at h3
  change |(M:ℝ) * (r * u i) - vec d v k i| ≤ (err:ℝ)
  rw [← hvec,abs_sub_comm]
  have heq : x i - (M:ℝ) * (r * u i) = x i - (u ⬝ᵥ x)*u i +
      (|u ⬝ᵥ x| - (M:ℝ)) * (r*u i) := by
    linear_combination -(u i)* he
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add h1 h3).trans (by norm_num [R,err]))

lemma axis_close (a : Spectrum (pop d)) {v : Table} {k t : ℕ}
    (h : checkRes d v k t = true) (hk : k < d)
    (hg : ∀ i : Fin d, i.val ≠ k → 1 ≤ |a.val i.val - ((t:ℝ)/M)|) :
    ∃ r : ℝ, r*r = 1 ∧ Close v k (r • a.vec ⟨k,hk⟩) := by
  obtain ⟨hx,hr⟩ := res_spec h
  have hd := dist_sq_mul_le_residual (laplacian_isSymm a.symm) a.orth
    (e := fun i => a.val i.val) a.eig (k₀ := ⟨k,hk⟩) (g := 1) (μ := (t:ℝ)/M)
    (fun i hi => sq_le_sq.mpr (by simpa using hg i (fun e => hi (Fin.ext e)))) (vec d v k)
  rw [one_pow,mul_one] at hd
  exact axis rfl (a.unit _) hx (dotProduct_self_eq_sq_add a.orth _ _) (hd.trans hr)

end Audit
end CycleSpectral
