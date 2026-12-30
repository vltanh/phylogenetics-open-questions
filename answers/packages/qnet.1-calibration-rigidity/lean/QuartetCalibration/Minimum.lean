module

public import QuartetCalibration.Cuts
public import QuartetCalibration.Geometry

@[expose] public section
namespace QuartetCalibration
open Finset
open scoped NNReal

theorem split_minimum {n : ℕ} (w : Split n → ℝ≥0) (s : Split n) :
    IsLeast {x : ℝ≥0 | ∃ q, displays s q ∧ profile w q = x} (w s) := by
  refine ⟨⟨corner s, (displays_corner_iff s s).mpr rfl,profile_corner w s⟩, ?_⟩
  rintro x ⟨q,h,rfl⟩
  have mem : s ∈ support q := mem_filter.mpr ⟨mem_univ s,h⟩
  exact single_le_sum (f:=w) (fun _ _ => by positivity) mem

theorem split_stability {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0) (s : Split n)
    (D : Fin n → Fin n → ℝ) (ε : ℝ) (err : ∀ i j, i ≠ j → |D i j - pathDist t w i j| ≤ ε)
    (r : ℝ) (least : IsLeast {x : ℝ | ∃ q : Quartet n, displays s q ∧
      fromPairs D (q.val 0) (q.val 1) (q.val 2) (q.val 3) = x} r) :
    |r - (w s : ℝ)| ≤ 2*ε := by
  obtain ⟨q,hq,h⟩ := least.1
  have low : (w s : ℝ) ≤ profile w q :=
    NNReal.coe_le_coe.mpr ((split_minimum w s).2 ⟨q,hq,rfl⟩)
  have high : r ≤ fromPairs D ((corner s).val 0) ((corner s).val 1)
    ((corner s).val 2) ((corner s).val 3) := least.2 ⟨corner s,(displays_corner_iff s s).mpr rfl,rfl⟩
  have a := abs_le.mp (uniform_quartet t w D ε err q)
  have b := abs_le.mp (uniform_quartet t w D ε err (corner s))
  rw [profile_corner] at b
  rw [abs_le]
  constructor <;> linarith

theorem gap_row {n : ℕ} (w : Split n → ℝ≥0) (a b c d : Fin n)
    (left : d < a) (mid : a < c) (right : c < b) :
    internalWeight w a b c d = 0 := by
  have h (s : Split n) : ¬ separates s a b c d := by
    unfold separates inside
    omega
  simp [internalWeight,h]

theorem gap_upper {n : ℕ} (t : Fin n → ℝ) (w : Split n → ℝ≥0)
    (D : Fin n → Fin n → ℝ) (ε : ℝ) (err : ∀ i j, i ≠ j → |D i j - pathDist t w i j| ≤ ε)
    (a b c d : Fin n) (left : d < a) (mid : a < c) (right : c < b) :
    fromPairs D a b c d ≤ 2*ε := by
  let q : Quartet n := ⟨![a,b,c,d],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all <;> omega⟩
  have h := (abs_le.mp (uniform_quartet t w D ε err q)).2
  rw [← recover_profile t, recover_internal] at h
  change fromPairs D a b c d - internalWeight w a b c d ≤ 2*ε at h
  rwa [gap_row w a b c d left mid right,sub_zero] at h

end QuartetCalibration
