module
public import F81Alignment.GTRAlignments

@[expose] public section
noncomputable section
open scoped BigOperators NNReal
namespace GTRAlignment

/-- Standard pruning on the competing split {0,1}|{2,3}. -/
def goodSite (K : ReversibleSemigroup) (l : QuartetLengths) (c : Column) : ℝ :=
  bridge K l.middle
    (fun x => emission K l.left₀ x (c 0) * emission K l.left₂ x (c 1))
    (fun y => emission K l.right₁ y (c 2) * emission K l.right₃ y (c 3))

def goodLikelihood (K : ReversibleSemigroup) (l : QuartetLengths) (A : Alignment) : ℝ :=
  (A.map (goodSite K l)).prod

def equalPendantLengths (middle pendant : ℝ≥0) : QuartetLengths :=
  ⟨pendant, pendant, middle, pendant, pendant⟩

def firstColumn : Column := fun i => some (if i.val < 2 then 0 else 2)
def secondColumn : Column := fun i => some (if i.val < 2 then 1 else 3)
def witnessAlignment : Alignment := [firstColumn, secondColumn]

theorem witness_fits : Fits witnessAlignment := by
  intro i
  fin_cases i <;> norm_num [row, witnessAlignment, firstColumn, secondColumn, input]

theorem witness_no_allgap : NoAllGapColumns witnessAlignment := by
  intro c hc
  simp only [witnessAlignment, List.mem_cons, List.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, by simp [firstColumn]⟩
  · exact ⟨0, by simp [secondColumn]⟩

theorem goodSite_nonneg (K : ReversibleSemigroup) (l : QuartetLengths) (c : Column) :
    0 ≤ goodSite K l c :=
  bridge_nonneg K l.middle _ _
    (fun x => mul_nonneg (emission_nonneg K l.left₀ x (c 0))
      (emission_nonneg K l.left₂ x (c 1)))
    (fun y => mul_nonneg (emission_nonneg K l.right₁ y (c 2))
      (emission_nonneg K l.right₃ y (c 3)))

/-- One chosen pair of hidden ancestral states is a nonnegative summand. -/
theorem bridge_point_lower (K : ReversibleSemigroup) (t : ℝ≥0) (f g : State → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) (a b : State) :
    K.freq.prob a * f a * (K.kernel t a b * g b) ≤ bridge K t f g := by
  have hi : K.kernel t a b * g b ≤ ∑ y, K.kernel t a y * g y :=
    Finset.single_le_sum (fun y _ => mul_nonneg (K.nonneg t a y) (hg y))
      (Finset.mem_univ b)
  calc
    K.freq.prob a * f a * (K.kernel t a b * g b) ≤
        K.freq.prob a * f a * (∑ y, K.kernel t a y * g y) :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (K.freq.nonneg a) (hf a))
    _ ≤ bridge K t f g :=
      Finset.single_le_sum (fun x _ =>
        mul_nonneg (mul_nonneg (K.freq.nonneg x) (hf x))
          (Finset.sum_nonneg fun y _ => mul_nonneg (K.nonneg t x y) (hg y)))
        (Finset.mem_univ a)

theorem goodSite_diagonal_lower (K : ReversibleSemigroup) (m p : ℝ≥0)
    (r q : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hd : ∀ a, r ≤ K.kernel p a a) (a b : State)
    (ht : q ≤ K.kernel m a b) (c : Column)
    (h₀ : c 0 = some a) (h₁ : c 1 = some a)
    (h₂ : c 2 = some b) (h₃ : c 3 = some b) :
    (K.freq.prob a * q) * r ^ 4 ≤ goodSite K (equalPendantLengths m p) c := by
  have hs (z : State) : r ^ 2 ≤ K.kernel p z z * K.kernel p z z := by
    simpa only [pow_two] using mul_le_mul (hd z) (hd z) hr (K.nonneg p z z)
  have hl := mul_le_mul_of_nonneg_left (hs a) (K.freq.nonneg a)
  have hright := mul_le_mul ht (hs b) (sq_nonneg r) (K.nonneg m a b)
  have hpoint :
      K.freq.prob a * (K.kernel p a a * K.kernel p a a) *
        (K.kernel m a b * (K.kernel p b b * K.kernel p b b)) ≤
      goodSite K (equalPendantLengths m p) c := by
    simpa only [goodSite, equalPendantLengths, h₀, h₁, h₂, h₃, emission] using
      bridge_point_lower K m
        (fun x => K.kernel p x a * K.kernel p x a)
        (fun y => K.kernel p y b * K.kernel p y b)
        (fun x => mul_nonneg (K.nonneg p x a) (K.nonneg p x a))
        (fun y => mul_nonneg (K.nonneg p y b) (K.nonneg p y b)) a b
  calc
    (K.freq.prob a * q) * r ^ 4 = (K.freq.prob a * r ^ 2) * (q * r ^ 2) := by ring
    _ ≤ (K.freq.prob a * (K.kernel p a a * K.kernel p a a)) *
        (K.kernel m a b * (K.kernel p b b * K.kernel p b b)) :=
      mul_le_mul hl hright (mul_nonneg hq (sq_nonneg r))
        (mul_nonneg (K.freq.nonneg a) (mul_nonneg (K.nonneg p a a) (K.nonneg p a a)))
    _ ≤ goodSite K (equalPendantLengths m p) c := hpoint

/-- A feasible strictly positive pendant construction follows from explicit kernel bounds. -/
theorem witness_likelihood_lower (K : ReversibleSemigroup) (m p : ℝ≥0)
    (r q : ℝ) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hf : ∀ a, K.freq.prob a = 1 / 4)
    (hd : ∀ a, r ≤ K.kernel p a a)
    (hAG : q ≤ K.kernel m 0 2) (hCT : q ≤ K.kernel m 1 3) :
    (q / 4) ^ 2 * r ^ 8 ≤ goodLikelihood K (equalPendantLengths m p) witnessAlignment := by
  have hA := goodSite_diagonal_lower K m p r q hr hq hd 0 2 hAG firstColumn
    (by rfl) (by rfl) (by rfl) (by rfl)
  have hC := goodSite_diagonal_lower K m p r q hr hq hd 1 3 hCT secondColumn
    (by rfl) (by rfl) (by rfl) (by rfl)
  rw [hf 0] at hA
  rw [hf 1] at hC
  calc
    (q / 4) ^ 2 * r ^ 8 = ((1 / 4 * q) * r ^ 4) * ((1 / 4 * q) * r ^ 4) := by ring
    _ ≤ goodSite K (equalPendantLengths m p) firstColumn *
        goodSite K (equalPendantLengths m p) secondColumn :=
      mul_le_mul hA hC (by positivity) (goodSite_nonneg K _ _)
    _ = goodLikelihood K (equalPendantLengths m p) witnessAlignment := by
      simp [goodLikelihood, witnessAlignment]

theorem explicit_lower_exceeds_upper :
    (15 / 1024 : ℝ) < (253 / 2048) ^ 2 * (255 / 256) ^ 8 := by norm_num

end GTRAlignment
