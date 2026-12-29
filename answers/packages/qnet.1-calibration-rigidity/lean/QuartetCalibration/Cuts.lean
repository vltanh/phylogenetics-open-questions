module

public import QuartetCalibration.CutDefs

@[expose] public section
namespace QuartetCalibration
open Finset
open scoped NNReal

theorem missing_resolution {n : ℕ} (s t u : Split n) (a b c d : Fin n)
    (p : separates s a b c d) (q : separates t a c b d) (v : separates u a d b c) :
    False := by
  unfold separates inside at p q v
  omega

theorem cut_identity {n : ℕ} (s : Split n) (a b c d : Fin n) (w : ℝ) :
    (w * cut s a c + w * cut s b d) - (w * cut s a b + w * cut s c d) =
      2 * ((if separates s a b c d then w else 0) -
        (if separates s a c b d then w else 0)) := by
  by_cases ha : inside s a <;> by_cases hb : inside s b <;>
    by_cases hc : inside s c <;> by_cases hd : inside s d <;>
      simp [cut,separates,ha,hb,hc,hd] <;> ring

theorem path_identity {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (a b c d : Fin n) :
    let D := pathDist t w
    (D a c + D b d) - (D a b + D c d) =
      2 * (internalWeight w a b c d - internalWeight w a c b d) := by
  intro D
  have u := sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun s _ => cut_identity s a b c d (w s : ℝ))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at u
  unfold D pathDist internalWeight
  linarith

theorem zero_alternative {n : ℕ} (w : Split n → ℝ≥0) (a b c d : Fin n) :
    internalWeight w a b c d = 0 ∨ internalWeight w a c b d = 0 ∨
      internalWeight w a d b c = 0 := by
  have pos (x y z : Fin n) (nz : internalWeight w a x y z ≠ 0) :
      ∃ s, separates s a x y z := by
    by_contra! h
    exact nz (by simp [internalWeight,h])
  by_contra! e
  obtain ⟨s,p⟩ := pos b c d e.1
  obtain ⟨t,q⟩ := pos c b d e.2.1
  obtain ⟨u,v⟩ := pos d b c e.2.2
  exact missing_resolution s t u a b c d p q v

theorem nonneg_internal {n : ℕ} (w : Split n → ℝ≥0) (a b c d : Fin n) :
    0 ≤ internalWeight w a b c d :=
  sum_nonneg (fun _ _ => by split <;> positivity)

theorem recover_internal {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (a b c d : Fin n) :
    fromPairs (pathDist t w) a b c d = internalWeight w a b c d := by
  have dc : pathDist t w d c = pathDist t w c d := by
    simp only [pathDist,cut,iff_comm (a:=inside _ d) (b:=inside _ c), add_comm (t d)]
  have comm : internalWeight w a b d c = internalWeight w a b c d := by
    apply sum_congr rfl
    intro s _
    by_cases hd : inside s d <;> by_cases hc : inside s c <;>
      simp [separates,hd,hc]
  have first := path_identity t w a b c d
  have other := path_identity t w a b d c
  dsimp only at other first
  rw [dc,comm] at other
  have x := nonneg_internal w a b c d
  have y := nonneg_internal w a c b d
  have z := nonneg_internal w a d b c
  unfold fromPairs extract
  rcases zero_alternative w a b c d with e|e|e <;>
    simp only [max_def] <;> split_ifs <;> linarith

theorem recover_profile {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (q : Quartet n) :
    fromPairs (pathDist t w) (q.val 0) (q.val 1) (q.val 2) (q.val 3) = profile w q := by
  rw [recover_internal]
  simp only [profile,support,NNReal.coe_sum,internalWeight]
  rw [sum_filter]
  rfl

theorem extract_lipschitz {x y z u v w ε : ℝ} (hx : |u-x| ≤ 2*ε)
    (hy : |v-y| ≤ 2*ε) (hz : |w-z| ≤ 2*ε) :
    |extract u v w - extract x y z| ≤ 2*ε := by
  rw [abs_le] at hx hy hz ⊢
  simp only [extract,max_def]
  split_ifs <;> constructor <;> linarith

theorem uniform_quartet {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0)
    (D : Fin n → Fin n → ℝ) (ε : ℝ) (err : ∀ i j, i ≠ j → |D i j - pathDist t w i j| ≤ ε)
    (q : Quartet n) :
    |fromPairs D (q.val 0) (q.val 1) (q.val 2) (q.val 3) - (profile w q : ℝ)| ≤ 2*ε := by
  rw [← recover_profile t]
  have pair (i j k l : Fin 4) (h : i ≠ j) (e : k ≠ l) :
      |D (q.val i) (q.val j) + D (q.val k) (q.val l) -
      (pathDist t w (q.val i) (q.val j) + pathDist t w (q.val k) (q.val l))| ≤ 2*ε := by
    have a := abs_le.mp (err _ _ (q.property.ne h))
    have b := abs_le.mp (err _ _ (q.property.ne e))
    rw [abs_le]
    constructor <;> linarith
  apply extract_lipschitz <;> apply pair <;> decide

theorem pooled_gap (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (ne : x ≠ y) :
    0 < extract (-Real.log ((x^2+y^2)/2))
      (-Real.log (((x+y)/2)^2)) (-Real.log (((x+y)/2)^2)) := by
  have gt : ((x+y)/2)^2 < (x^2+y^2)/2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  have g := Real.log_lt_log (by positivity) gt
  rw [extract,max_self]
  exact lt_max_of_lt_right (by linarith)

end QuartetCalibration
