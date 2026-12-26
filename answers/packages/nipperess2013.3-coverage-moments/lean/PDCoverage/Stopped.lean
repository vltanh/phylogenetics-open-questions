module
public import PDCoverage.Process
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PDCoverage
open Finset
open scoped Classical

theorem signedStop {A : Type*} [DecidableEq A] (P : Finset A) (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (B : Finset A) (D : List (Finset A)) :
    law P stop (fun X => pay X * avoids X B * hits X D) =
      stoppedHit P stop pay B D := by
  induction D generalizing B with
  | nil => simpa [law,stoppedHit,hits,avoids] using avoidStop stop pay B P.card ∅ P
  | cons G D ih =>
    have u (X : Finset A) : pay X * avoids X B * hits X (G :: D) =
        pay X * avoids X B * hits X D - pay X * avoids X (B ∪ G) * hits X D := by
      by_cases h : Disjoint X B <;> by_cases g : Disjoint X G <;>
        simp [avoids,hits,h,g]
    simp only [stoppedHit,← ih,law]
    simp_rw [u]
    exact runSub _ _ _ _ _ _

theorem hitStop {A : Type*} [DecidableEq A] (P : Finset A) (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (D : List (Finset A)) :
    law P stop (fun X => pay X * hits X D) = stoppedHit P stop pay ∅ D := by
  simpa [avoids] using signedStop P stop pay ∅ D

theorem firstStop {A E : Type*} [DecidableEq A] (P : Finset A) (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (es : Finset E) (l : E → ℚ) (need : E → List (Finset A)) :
    law P stop (fun X => pay X * pd es l need X) = raw P stop pay es l need := by
  have u (X : Finset A) : pay X * pd es l need X =
      ∑ e ∈ es, l e * (pay X * hits X (need e)) := by
    rw [pd,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold law
  simp_rw [u]
  rw [runSum]
  apply sum_congr rfl
  intro e he
  rw [runMul,← hitStop]
  rfl

theorem secondStop {A E : Type*} [DecidableEq A] (P : Finset A) (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (es : Finset E) (l : E → ℚ) (need : E → List (Finset A)) :
    law P stop (fun X => pay X * pd es l need X ^ 2) = squareRaw P stop pay es l need := by
  have u (X : Finset A) : pay X * pd es l need X ^ 2 =
      ∑ e ∈ es, ∑ f ∈ es, l e * l f * (pay X * hits X (need e ++ need f)) := by
    rw [pow_two,pd,sum_mul,mul_sum]
    apply sum_congr rfl
    intro e he
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro f hf
    rw [hits_append]
    ring
  unfold law
  simp_rw [u]
  rw [runSum]
  apply sum_congr rfl
  intro e he
  rw [runSum]
  apply sum_congr rfl
  intro f hf
  rw [runMul,← hitStop]
  rfl

theorem varianceStop {A E : Type*} [DecidableEq A] (P : Finset A) (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (es : Finset E) (l : E → ℚ) (need : E → List (Finset A))
    (pos : 0 < law P stop pay) :
    let μ := raw P stop pay es l need / law P stop pay
    law P stop (fun X => pay X * (pd es l need X - μ)^2) / law P stop pay =
      squareRaw P stop pay es l need / law P stop pay - μ^2 := by
  intro μ
  have u (X : Finset A) : pay X * (pd es l need X - μ)^2 =
      pay X * pd es l need X ^ 2 -
        (2 * μ * (pay X * pd es l need X) - μ^2 * pay X) := by ring
  simp_rw [u]
  unfold law
  rw [runSub,runSub,runMul,runMul]
  unfold μ
  unfold law at pos
  have a := firstStop P stop pay es l need
  have b := secondStop P stop pay es l need
  unfold law at a b
  rw [a,b]
  unfold law
  field_simp
  ring

end PDCoverage
