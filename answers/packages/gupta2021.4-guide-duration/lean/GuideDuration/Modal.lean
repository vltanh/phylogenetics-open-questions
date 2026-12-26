module
public import GuideDuration.Bounds

@[expose] public noncomputable section
namespace GuideDuration
open scoped BigOperators
open Choice

lemma law_example : IsLaw exampleLaw := by
  constructor
  · intro i; cases i <;> norm_num [exampleLaw]
  · rw [show (Finset.univ : Finset Choice) = {worst,guide,best} by decide]
    norm_num [exampleLaw]

lemma num (f : Law) : (∑ i, f i) = f worst + f guide + f best := by
  rw [show (Finset.univ : Finset Choice) = {worst,guide,best} by decide]
  simp [add_assoc]

lemma freq_expansion {burn samples : ℕ}
    (path : Fin (burn + samples) → Choice) (f : Law) :
    retained burn samples path f =
      (frequency (burn := burn) (samples := samples) path worst : ℚ) * f worst +
      (frequency (burn := burn) (samples := samples) path guide : ℚ) * f guide +
      (frequency (burn := burn) (samples := samples) path best : ℚ) * f best := by
  let y : Fin samples → Choice :=
    fun i => path ⟨burn + i.val, Nat.add_lt_add_left i.isLt burn⟩
  have eq (x : Choice) : (frequency (burn := burn) (samples := samples) path x : ℚ) * f x =
      ∑ i : Fin samples, if y i = x then f x else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  rw [eq,eq,eq,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change f (y i) = _
  cases y i <;> simp

theorem modal_bounds (burn samples : ℕ) (path : Fin (burn + samples) → Choice)
    (y : Choice) (opt : ∀ i, frequency (burn := burn) (samples := samples) path i ≤
      frequency (burn := burn) (samples := samples) path y) :
    retained burn samples path low ≤ (samples : ℚ) * (exampleLaw guide - exampleLaw y) ∧
    (samples : ℚ) * (exampleLaw guide - exampleLaw y) ≤ retained burn samples path high := by
  let k := frequency (burn := burn) (samples := samples) path
  have tot := freq_expansion (burn := burn) (samples := samples) path (fun _ => 1)
  have size : (samples : ℚ) = k worst + (k guide : ℚ) + k best := by
    simpa [retained,k] using tot
  rw [freq_expansion,freq_expansion,size]
  change ((k worst : ℚ) * _ + (k guide : ℚ) * _ + (k best : ℚ) * _ ≤ _ ∧
    _ ≤ (k worst : ℚ) * _ + (k guide : ℚ) * _ + (k best : ℚ) * _)
  have p : (k worst : ℚ) ≤ k y := Nat.cast_le.mpr (opt _)
  have q : (k guide : ℚ) ≤ k y := Nat.cast_le.mpr (opt _)
  have r : (k best : ℚ) ≤ k y := Nat.cast_le.mpr (opt _)
  have a : (0:ℚ) ≤ k worst := by positivity
  have b : (0:ℚ) ≤ k guide := by positivity
  have c : (0:ℚ) ≤ k best := by positivity
  cases y <;> norm_num [low,high,exampleLaw] <;> constructor <;> linarith

end GuideDuration
