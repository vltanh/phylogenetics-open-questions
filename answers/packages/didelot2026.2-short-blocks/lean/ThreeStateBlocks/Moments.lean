module

public import ThreeStateBlocks.Frame
public import ThreeStateBlocks.Observe

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

lemma emptyForecast (z : Params K) :
    forecast z.P z.p [] = z.frame 1 0 0 := emptyFrame z

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma skippedForecast (z : Params K) (hz : z.interior)
    (xs : List (Option K)) (x y t : K) (hf : forecast z.P z.p xs = z.frame x y t) :
    forecast z.P z.p (none::xs) = z.frame x (z.alpha*y) (z.beta*t) := by
  simp [forecast, testRow, hf, (transitionFrame z hz _ _ _).1]

lemma skipMany (z : Params K) (hz : z.interior) (xs : List (Option K))
    (x y t : K) (hf : forecast z.P z.p xs = z.frame x y t) (k : ℕ) :
    forecast z.P z.p (List.replicate k none ++ xs) =
      z.frame x (z.alpha^k*y) (z.beta^k*t) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, skippedForecast z hz _ _ _ _ ih,
      pow_succ', pow_succ', mul_assoc, mul_assoc]

lemma centeredForecast (z : Params K) (hz : z.interior)
    (xs : List (Option K)) (x y t : K) (hf : forecast z.P z.p xs = z.frame x y t) (k : ℕ) :
    forecast z.P z.p (some z.mu :: (List.replicate k none ++ xs)) =
      z.frame (z.r*z.s*z.d*(z.alpha^(k+1)*y) + z.B*(z.beta^(k+1)*t))
        (z.d*x + z.phi*(z.alpha^(k+1)*y) - z.v*(z.beta^(k+1)*t))
        (x - z.r*(z.alpha^(k+1)*y) + z.psi*(z.beta^(k+1)*t)) := by
  rw [forecast, skipMany z hz _ _ _ _ hf, (transitionFrame z hz _ _ _).1,
    pow_succ', pow_succ', mul_assoc z.alpha, mul_assoc z.beta]
  exact productFrame z _ _ _

lemma singleForecast (z : Params K) (hz : z.interior) :
    forecast z.P z.p [some z.mu] = z.frame 0 z.d 1 := by
  simpa using centeredForecast z hz _ _ _ _ (emptyForecast z) 0

lemma readFrame (z : Params K) (hz : z.interior)
    (xs : List (Option K)) (x y t : K) (hf : forecast z.P z.p xs = z.frame x y t) :
    z.probes xs = x := by
  unfold Params.probes observe
  rw [hf]
  exact (transitionFrame z hz _ _ _).2

lemma firstMoment (z : Params K) (hz : z.interior) :
    z.probes [some 0] = z.mu := by
  have he : z.P.mulVec (forecast z.P z.p []) = fun _ => 1 := by
    rw [emptyForecast, (transitionFrame z hz _ _ _).1, emptyFrame z]
    simp
  unfold Params.probes observe
  rw [forecast, he]
  simp only [testRow, sub_zero, mul_one]
  exact average z hz

/-- `thm:covariance` Two observed bits at positive lag have covariance equal to the hidden covariance. -/
theorem pairedMoment (z : Params K) (hz : z.interior) (k : ℕ) :
    z.probes (some z.mu :: (List.replicate k none ++ [some z.mu])) = z.C (k+1) := by
  rw [readFrame z hz _ _ _ _ (centeredForecast z hz _ _ _ _ (singleForecast z hz) k)]
  unfold Params.C Params.A
  ring

/-- `thm:covariance` Centred triples separate the signed contrast from the satellite skew. -/
theorem tripleMoment (z : Params K) (hz : z.interior) (k l : ℕ) :
    z.probes (some z.mu :: (List.replicate k none ++
      some z.mu :: (List.replicate l none ++ [some z.mu]))) = z.T (k+1) (l+1) := by
  rw [readFrame z hz _ _ _ _ (centeredForecast z hz _ _ _ _
    (centeredForecast z hz _ _ _ _ (singleForecast z hz) l) k)]
  unfold Params.T Params.c Params.A Params.B
  simp only [pow_add]
  ring

/-- `thm:covariance` The consecutive centred fourth moment retains the missing mode when the centre equals the satellite mean. -/
theorem fourthMoment (z : Params K) (hz : z.interior) :
    z.probes [some z.mu, some z.mu, some z.mu, some z.mu] = z.quad := by
  have hf := centeredForecast z hz _ _ _ _ (centeredForecast z hz _ _ _ _
    (centeredForecast z hz _ _ _ _ (singleForecast z hz) 0) 0) 0
  simp only [List.replicate_zero, List.nil_append] at hf
  rw [readFrame z hz _ _ _ _ hf]
  unfold Params.quad Params.C Params.c Params.A Params.B
  ring

end ThreeStateBlocks
