import ATRSpan.Tree

noncomputable section
open scoped BigOperators
namespace ATRSpan
variable {κ J : Type*} [Fintype κ] [DecidableEq κ]

def modeValue (f : J → κ → ℝ) : Option J → κ → ℝ
  | none, _ => 1
  | some j, a => f j a

def modeKernel (π : κ → ℝ) (f : J → κ → ℝ) : Option J → Kernel κ
  | none => refresh π
  | some j => projection π f j

def modeChoice (π : κ → ℝ) (f : J → κ → ℝ) (j₀ : J) : Option J → Bool → Kernel κ
  | none, _ => spectralKernel π f j₀ 0
  | some j, b => choiceKernel π f j b

def modeCoeff (f : J → κ → ℝ) : Option J → Bool → ℝ
  | none, b => if b then 0 else 1
  | some j, b => choiceCoeff f j b

def cubicMoment (π : κ → ℝ) (f : J → κ → ℝ) (i j k : Option J) : ℝ :=
  ∑ a, π a * (modeValue f i a * modeValue f j a * modeValue f k a)

def modeTensor {ι : Type*} [Fintype ι] (π : κ → ℝ) (f : J → κ → ℝ)
    (m : ι → Option J) : (ι → κ) → ℝ :=
  fun x => ∏ i, π (x i) * modeValue f (m i) (x i)

theorem modeKernel_apply (π : κ → ℝ) (f : J → κ → ℝ) (m : Option J) (a b : κ) :
    modeKernel π f m a b = π b * modeValue f m a * modeValue f m b := by
  cases m <;> simp [modeKernel, modeValue, refresh, projection]

theorem modeKernel_as_choices (π : κ → ℝ) (f : J → κ → ℝ) (j₀ : J) (m : Option J) :
    modeKernel π f m = ∑ b : Bool, modeCoeff f m b • modeChoice π f j₀ m b := by
  cases m with
  | none => simp [modeKernel, modeCoeff, modeChoice, spectralKernel_zero, Fintype.sum_bool]
  | some j => exact projection_as_choices π f j

theorem modeChoice_good (π : κ → ℝ) (f : J → κ → ℝ) (j₀ : J)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f) (t : Shape)
    (mode : Shape.Edge t → Option J) (b : Shape.Edge t → Bool) :
    GoodTreeKernels π t (fun e => modeChoice π f j₀ (mode e) (b e)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e a c
    cases he : mode e with
    | none => simpa [modeChoice, he, spectralKernel_zero] using refresh_positive π hπ a c
    | some j =>
      cases hb : b e
      · simpa [modeChoice, he, choiceKernel, hb, spectralKernel_zero] using refresh_positive π hπ a c
      · simpa [modeChoice, he, choiceKernel, hb] using spectralKernel_positive π f hπ j a c
  · intro e
    dsimp only
    cases mode e <;> simp only [modeChoice, choiceKernel] <;> exact spectralKernel_stochastic π f hs hm _ _
  · intro e
    dsimp only
    cases mode e <;> simp only [modeChoice, choiceKernel] <;> exact spectralKernel_stationary π f hs hm _ _
  · intro e
    dsimp only
    cases mode e <;> simp only [modeChoice, choiceKernel] <;> exact spectralKernel_reversible π f _ _
  · intro e d
    dsimp only
    cases mode e <;> cases mode d <;> simp only [modeChoice, choiceKernel] <;> exact spectralKernel_commute π f hm ho _ _ _ _

theorem tree_mode_expansion (π : κ → ℝ) (f : J → κ → ℝ) (j₀ : J)
    (t : Shape) (mode : Shape.Edge t → Option J) :
    treeLaw π t (fun e => modeKernel π f (mode e)) =
      ∑ b : Shape.Edge t → Bool,
        (∏ e, modeCoeff f (mode e) (b e)) •
          treeLaw π t (fun e => modeChoice π f j₀ (mode e) (b e)) := by
  simp_rw [← treeLawML_apply]
  have hmode : (fun e => modeKernel π f (mode e)) =
      fun e => ∑ b : Bool, modeCoeff f (mode e) b • modeChoice π f j₀ (mode e) b :=
    funext fun e => modeKernel_as_choices π f j₀ (mode e)
  rw [hmode]
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact MultilinearMap.map_smul_univ _ _ _

theorem tree_mode_mem (π : κ → ℝ) (f : J → κ → ℝ) (j₀ : J)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f) (t : Shape)
    (mode : Shape.Edge t → Option J) :
    treeLaw π t (fun e => modeKernel π f (mode e)) ∈ treeSpan π t := by
  rw [tree_mode_expansion π f j₀]
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨_, modeChoice_good π f j₀ hπ hs hm ho t mode b, rfl⟩

/-- Relabelling a span witness preserves actual tree-model membership. -/
def relabelTensor {ι : Type*} (t : Shape) (labels : Shape.Leaf t ≃ ι) :
    TreeTensor t κ →ₗ[ℝ] ((ι → κ) → ℝ) where
  toFun p := fun x => p (x ∘ labels)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabel_mem_phyloSpan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : κ → ℝ) (t : Shape) (labels : Shape.Leaf t ≃ ι)
    (p : TreeTensor t κ) (hp : p ∈ treeSpan π t) :
    relabelTensor t labels p ∈ phyloSpan π := by
  have hle : treeSpan π t ≤ (phyloSpan π).comap (relabelTensor t labels) := by
    apply Submodule.span_le.mpr
    rintro q ⟨M, hM, rfl⟩
    exact Submodule.subset_span ⟨t, labels, M, hM, rfl⟩
  exact hle hp

end ATRSpan
