module
public import CompleteMDC.Blocks
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

theorem mixture (n a b t q y : ℝ) (hn : 1024 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (cap : a+b ≤ 2*n)
    (triples : t = mixed n a b*((a+b-2)/(2*n)))
    (complete : q = mixed n a b*((a-1)*(b-1)/(n*(n-1))))
    (tails : y ≤ q*(1/100 + ((a+b)/(2*n))^5/2)) :
    base n a b + t + q + y ≤
      nominal n (a+b) + a*b/(2*(n-1))*excess ((a+b)/(2*n)) := by
  have p : 0 < n := by linarith
  have h : 0 < n-1 := by linarith
  have x : 0 ≤ (a+b)/(2*n) := div_nonneg (by linarith) (by positivity)
  have u : 0 ≤ mixed n a b := by
    have la : 0 < a := by linarith
    have lb : 0 < b := by linarith
    unfold mixed
    positivity
  have v : t ≤ mixed n a b*((a+b)/(2*n)) := by
    rw [triples]
    gcongr
    linarith
  have r : q ≤ mixed n a b*((a+b)/(2*n))^2 := by
    rw [complete]
    exact mul_le_mul_of_nonneg_left (quartetBound n a b hn ha hb cap) u
  have id : base n a b = nominal n (a+b) - mixed n a b := by
    unfold base nominal mixed
    field_simp
    ring
  rw [id,← show mixed n a b = a*b/(2*(n-1)) from rfl,excess]
  have z := mul_le_mul_of_nonneg_right r
    (show 0 ≤ 1/100 + ((a+b)/(2*n))^5/2 by positivity)
  linarith only [z,v,r,tails]

theorem cladeData (n : ℝ) (a b : ℕ) (t q y : ℝ)
    (hn : 1024 ≤ n) (cap : (a:ℝ)+b ≤ 2*n)
    (triples : t = mixed n a b*(((a:ℝ)+b-2)/(2*n)))
    (complete : q = mixed n a b*(((a:ℝ)-1)*((b:ℝ)-1)/(n*(n-1))))
    (pos : 0 ≤ y) (tails : y ≤ q*(1/100 + ((a+b)/(2*n))^5/2)) :
    admissible n (a+b) (a*b) (base n a b + t + q + y) := by
  refine ⟨by push_cast; nlinarith [sq_nonneg ((a:ℝ)-b)], ?_⟩
  by_cases z : a*b = 0
  · have u : mixed n a b = 0 := by unfold mixed; rw [← Nat.cast_mul,z]; simp
    rw [u,zero_mul] at triples complete
    rw [complete,zero_mul] at tails
    have e : base n a b = nominal n (a+b) := by
      obtain ha|hb := Nat.mul_eq_zero.mp z
      · simp [ha,base,nominal]
      simp [hb,base,nominal]
    simp [triples,complete,tails.antisymm pos,e,z]
  refine ⟨fun eq => (z eq).elim, ?_⟩
  rw [Nat.cast_mul]
  have l : 1 ≤ a := by by_contra e; apply z; rw [show a=0 by omega,zero_mul]
  have r : 1 ≤ b := by by_contra e; apply z; rw [show b=0 by omega,mul_zero]
  exact mixture n a b t q y hn (by exact_mod_cast l) (by exact_mod_cast r)
    cap triples complete tails

end CompleteMDC
