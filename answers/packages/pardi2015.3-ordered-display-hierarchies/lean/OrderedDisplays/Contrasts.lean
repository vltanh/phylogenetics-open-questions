module

public import OrderedDisplays.Quartets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Quartet.Tripod

def allSigns (x : Pattern) : ℝ := sign x.1 * ∏ j, sign (x.2 j)

lemma arm_prod (z : Arm → ℝ) :
    ∑ s, armMass z s * (∏ i, sign (s i)) = ∏ i, z i := by
  let f : Arm → Bool → ℝ := fun i b => spinMass (z i) b * sign b
  have e (i) : ∑ b, f i b = z i := spin_first _
  rw [← show (∏ i, ∑ b, f i b) = ∏ i, z i from by simp only [e], Fintype.prod_sum]
  simp only [armMass, f, Finset.prod_mul_distrib]

lemma three_prod (v : Arm → ℝ) {i j k : Arm} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∏ a, v a = v i * v j * v k := by
  have eq : (Finset.univ : Finset Arm) = {i,j,k} := by
    revert i j k
    decide
  rw [eq,Finset.prod_insert (by simp [hij,hik]),Finset.prod_insert (by simp [hjk]),
    Finset.prod_singleton,mul_assoc]

lemma sample_prod (h : Noise) {i j k : Arm} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    allSigns (sample i h) =
      (sign (h.2.1 j) * sign (h.2.1 k)) * (∏ a, sign (h.2.2.1 a)) * sign h.2.2.2 := by
  unfold allSigns
  rw [three_prod _ hij hik hjk,three_prod _ hij hik hjk]
  simp only [sample,sign_xor]
  have sq (b) : sign b ^ 2 = 1 := by rw [pow_two, sign_mul_self]
  have four (b) : sign b ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl,pow_mul,sq,one_pow]
  ring_nf
  simp only [four,sq,mul_one,one_mul]

variable (A : Tripod)

lemma all_moment {i j k : Arm} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ x, A.column i x * allSigns x) = bMoment i (A.column i) * aMoment j k (A.column i) := by
  rw [A.expectation,A.b_moment,A.a_moment _ _ _ hjk]
  have eq := noise_split (spinMass 0)
    (fun s => armMass A.inner s * (sign (s j) * sign (s k)))
    (fun s => armMass A.outer s * (∏ a, sign (s a))) (fun s => spinMass (A.tip i) s * sign s)
  rw [spin_total,arm_second,arm_prod,spin_first,three_prod _ hij hik hjk] at eq
  simp only [hjk,ite_false,ite_true] at eq ⊢
  convert eq using 1
  · exact Finset.sum_congr rfl fun h _ => by rw [sample_prod h hij hik hjk,weight];ring
  · ring

def contrast (v : Pattern → ℝ) (i j k : Arm) (x : Pattern) : ℝ :=
  allSigns x + sign x.1 * sign (x.2 i) * aMoment j k v -
    sign x.1 * sign (x.2 j) * aMoment i k v - sign x.1 * sign (x.2 k) * aMoment i j v

def amp (i j k : Arm) : ℝ :=
  2 * (bMoment i (A.column i) * aMoment j k (A.column i) -
       bMoment j (A.column i) * aMoment i k (A.column i))

lemma amp_pos {i j k : Arm} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < A.amp i j k := mul_pos (by norm_num) (sub_pos.mpr (A.split_score hij hik hjk))

lemma contrast_mean (v : Pattern → ℝ)
    (agree : ∀ l, ∀ x y, x ≠ y → aMoment x y v = aMoment x y (A.column l))
    {i j k : Arm} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Arm) :
    (∑ x, A.column l x * contrast v i j k x) = A.amp i j k * atom i l := by
  have cases3 : l = i ∨ l = j ∨ l = k := by
    revert i j k l
    decide
  have eq : (∑ x, A.column l x * contrast v i j k x) =
      (∑ x, A.column l x * allSigns x) + bMoment i (A.column l) * aMoment j k (A.column l) -
      bMoment j (A.column l) * aMoment i k (A.column l) -
      bMoment k (A.column l) * aMoment i j (A.column l) := by
    simp only [contrast,agree l _ _ hjk,agree l _ _ hik,agree l _ _ hij,
      bMoment,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [eq,amp,atom]
  rcases cases3 with rfl | rfl | rfl
  · rw [A.all_moment hij hik hjk]
    simp only [ite_true,mul_one]
    rw [A.b_moment _ j,A.b_moment _ k,A.a_moment _ _ _ hik,A.a_moment _ _ _ hij]
    simp only [Ne.symm hij,Ne.symm hik,ite_false]
    ring
  · rw [A.all_moment hij.symm hjk hik]
    simp only [hij,ite_false,mul_zero]
    rw [A.b_moment _ i,A.b_moment _ k,A.a_moment _ _ _ hjk,A.a_moment _ _ _ hij]
    simp only [hij,hjk.symm,ite_false]
    ring
  · rw [A.all_moment hik.symm hjk.symm hij]
    simp only [hik,ite_false,mul_zero]
    rw [A.b_moment _ i,A.b_moment _ j,A.a_moment _ _ _ hjk,A.a_moment _ _ _ hik]
    simp only [hik,hjk,ite_false]
    ring

end Quartet.Tripod

end OrderedDisplays
