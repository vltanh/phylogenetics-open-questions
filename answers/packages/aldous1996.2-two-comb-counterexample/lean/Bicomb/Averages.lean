module

public import Bicomb.ShapeOrbit
public import Bicomb.CherryDeletion
public import Bicomb.Profile

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {p : Law} {x s : Labels}

theorem expect_branch (p : Law) (x : Labels) :
    expect p x (branchValue x) = bMass p x := by
  unfold expect bMass mass
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hb : branching x h <;> simp [branchValue, hb]

theorem mass_bounds (hp : ProbabilityLaw p) (hx : x.Nonempty) (f : Hierarchy → Prop) :
    0 ≤ mass p x f ∧ mass p x f ≤ 1 := by
  have hn := (hp x hx).1
  constructor
  · apply Finset.sum_nonneg
    intro h _
    split
    · exact hn h
    · exact le_rfl
  · rw [← (hp x hx).2.2]
    refine Finset.sum_le_sum fun h _ => ?_
    simp only [↓reduceIte]
    split
    · exact le_rfl
    · exact hn h

theorem expect_congr_rep (hsup : BicombSupport p) (hx : x.Nonempty)
    {f g : Hierarchy → ℝ} (e : ∀ h l r, Represents x h l r → f h = g h) :
    expect p x f = expect p x g := by
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hz : p x h = 0
  · simp [hz]
  obtain ⟨l,r,hr⟩ := (history_iff_represents _ _).mp (hsup x hx h hz)
  rw [e _ _ _ hr]

theorem expect_sum {α : Type} (p : Law) (x : Labels) (t : Finset α)
    (f : α → Hierarchy → ℝ) :
    expect p x (fun h => ∑ a ∈ t, f a h) = ∑ a ∈ t, expect p x (f a) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem restriction_space (h : Hierarchy) (s : Labels) :
    restrictTree h s ∈ s.powerset.powerset := by
  apply Finset.mem_powerset.mpr
  intro a ha
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
  exact Finset.mem_powerset.mpr Finset.inter_subset_right

/-- Integrate a statistic of the complement against a joint mass function. -/
theorem joint_average (p : Law) (x s : Labels) (f : Hierarchy → ℝ)
    (g : Hierarchy → Prop) :
    expect p x (fun h => if g h then f (restrictTree h s) else 0) =
      ∑ t ∈ s.powerset.powerset, mass p x (fun h => g h ∧ restrictTree h s = t) * f t := by
  simp only [mass, expect, Finset.sum_mul]
  rw [Finset.sum_comm (s := s.powerset.powerset)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single_of_mem (restrictTree h s) (restriction_space h s) (by
    intro a _ ha
    simp [Ne.symm ha])]
  by_cases hgh : g h <;> simp [hgh]

theorem sample_average (hsam : SamplingConsistent p) (hs : s.Nonempty)
    (hsx : s ⊆ x) (f : Hierarchy → ℝ) :
    expect p x (fun h => f (restrictTree h s)) = expect p s f := by
  have e := joint_average p x s f (fun _ => True)
  simpa only [true_and, ↓reduceIte, hsam x s hs hsx, expect] using e

theorem erased_average (hsam : SamplingConsistent p)
    (hn : 2 ≤ x.card) (f : Labels → Hierarchy → ℝ)
    (hinv : ∀ y z : Labels, y.card = z.card → expect p y (f y) = expect p z (f z)) :
    expect p x (fun h => ∑ a ∈ x, f (x \ {a}) (restrictTree h (x \ {a}))) =
      x.card * expect p (Finset.range (x.card-1)) (f (Finset.range (x.card-1))) := by
  rw [expect_sum p x x (fun a h => f (x \ {a}) (restrictTree h (x \ {a})))]
  conv_rhs => rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro a ha
  have size : (x \ {a}).card = x.card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha), Finset.card_singleton]
  rw [sample_average hsam (Finset.card_pos.mp (by omega : 0 < (x \ {a}).card))
    Finset.sdiff_subset]
  exact hinv _ _ (by rw [size, Finset.card_range])

theorem averaged_loss (he : Exchangeable p) (hsam : SamplingConsistent p)
    (hsup : BicombSupport p) (hn : 4 ≤ x.card) :
    (x.card : ℝ) * (bMass p x - bMass p (Finset.range (x.card-1))) = 2 * sideMass p x 2 := by
  have hx : x.Nonempty := Finset.card_pos.mp (by omega)
  have e := erased_average hsam (by omega : 2 ≤ x.card) branchValue (by
    intro y z h
    rw [expect_branch, expect_branch, bMass_congr he h])
  rw [expect_congr_rep hsup hx (g := fun h => x.card * branchValue x h - 2 * sides 2 x h)
    (fun _ _ _ hr => tip_loss hr hn), expect_branch] at e
  rw [← expect_branch]
  simp only [expect, sideMass, mul_sub, Finset.sum_sub_distrib, mul_left_comm (p x _) (x.card : ℝ),
    mul_left_comm (p x _) 2, ← Finset.mul_sum] at e ⊢
  linarith

theorem averaged_shift (he : Exchangeable p) (hsam : SamplingConsistent p)
    (hsup : BicombSupport p) (i : ℕ) (hi : 2 ≤ i) (hn : i + 3 ≤ x.card) :
    (x.card : ℝ) * sideMass p (Finset.range (x.card-1)) i =
      ((i : ℝ)+1) * sideMass p x (i+1) + (x.card - (i : ℝ)) * sideMass p x i := by
  have hx : x.Nonempty := Finset.card_pos.mp (by omega)
  have e := erased_average hsam (by omega : 2 ≤ x.card) (sides i)
    (fun _ _ h => sideMass_congr he h i)
  rw [expect_congr_rep hsup hx (g := fun h => ((i : ℝ)+1) * sides (i+1) x h +
    (x.card - (i : ℝ)) * sides i x h) (fun _ _ _ hr => tip_shift hr i hi hn)] at e
  symm
  simpa only [expect, sideMass, mul_add, Finset.sum_add_distrib, mul_left_comm (p x _) ((i : ℝ)+1),
    mul_left_comm (p x _) (x.card - (i : ℝ)), ← Finset.mul_sum] using e

end Bicomb
