module

public import SplitTest.Retained

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {n : ℕ} {E : Type*} {D : E ↪ ℕ × ℕ}

theorem neighbor (hd : labels n D) (i : E) : ∃ j, crosses D i j := by
  obtain ⟨p,r,h⟩ := (hd _).mp ⟨i,rfl⟩
  by_cases z : (D i).1 = 0
  · have bound : (D i).2 ≠ n-1 := fun e => h (Prod.ext z e)
    obtain ⟨j,eq⟩ := (hd ((D i).2 - 1,(D i).2 + 1)).mpr
      (by unfold internal; simp; omega)
    exact ⟨j,Or.inl (by unfold interlaces; rw [eq]; simp; omega)⟩
  obtain ⟨j,eq⟩ := (hd ((D i).1 - 1,(D i).1 + 1)).mpr
    (by unfold internal; simp; omega)
  exact ⟨j,Or.inr (by unfold interlaces; rw [eq]; simp; omega)⟩

variable [Fintype E] [DecidableEq E]

theorem positive_envelope (D : E ↪ ℕ × ℕ) (p : E → ℝ) (pos : ∀ i, 0 < p i) {v : ℝ}
    (opt : IsGreatest {w : ℝ | ∃ S, MaxCompatible (crosses D) S ∧ (∏ i ∈ S, p i) = w} v) :
    (⨆ S : {S : Finset E // MaxCompatible (crosses D) S},
      1 - ∏ i ∈ univ \ S.val, ENNReal.ofReal (p i)) =
        1 - ENNReal.ofReal ((∏ i, p i) / v) := by
  obtain ⟨S,hs,ev⟩ := opt.1
  have eq (U : Finset E) : (∏ i ∈ univ \ U, ENNReal.ofReal (p i)) =
      ENNReal.ofReal ((∏ i, p i) / ∏ i ∈ U, p i) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (pos i).le)]
    congr 1
    rw [eq_div_iff (prod_pos (s:=U) (fun i _ => pos i)).ne']
    exact prod_sdiff (subset_univ _)
  apply le_antisymm
  · apply iSup_le
    intro s
    rw [eq]
    refine tsub_le_tsub_left (ENNReal.ofReal_le_ofReal ?_) _
    exact div_le_div_of_nonneg_left (prod_nonneg (fun i _ => (pos i).le))
      (prod_pos (fun i _ => pos i)) (opt.2 ⟨_,s.property,rfl⟩)
  apply le_iSup_of_le (⟨S,hs⟩ : {S : Finset E // MaxCompatible (crosses D) S})
  rw [eq,ev]

theorem zero_envelope (hd : labels n D) (p : E → ℝ) (zero : ∃ i, p i = 0) :
    (⨆ S : {S : Finset E // MaxCompatible (crosses D) S},
      1 - ∏ i ∈ univ \ S.val, ENNReal.ofReal (p i)) = 1 := by
  obtain ⟨i,hi⟩ := zero
  obtain ⟨j,c⟩ := neighbor hd i
  have single : Compatible (crosses D) {j} := by
    simp [Compatible,crosses,interlaces]
  obtain ⟨S,sub,ms⟩ := extend_compatible (crosses D) (fun _ _ => Or.symm) (cross_irrefl D) single
  have miss : i ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,fun v =>
    ms.1 i v j (sub (mem_singleton_self _)) c⟩
  apply le_antisymm (iSup_le fun _ => tsub_le_self)
  apply le_iSup_of_le (⟨S,ms⟩ : {S : Finset E // MaxCompatible (crosses D) S})
  rw [prod_eq_zero miss (by rw [hi,ENNReal.ofReal_zero]),tsub_zero]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem uniform_circle (hn : 4 ≤ n) (hd : labels n D) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : E → Ω → ℝ) (t : E → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q : ℝ≥0∞) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = q) :
    (⨆ θ : {θ : E → ℝ // NullSignal (crosses D) θ},
      μ (rejection (crosses D) Z t θ.val)) = 1 - q ^ ((n-2)*(n-3)/2) :=
  uniform_null_envelope (crosses D) μ Z t (fun _ _ => Or.symm) (cross_irrefl D)
    hZ hind q _ hq (fun s => excluded hn hd s.property)

theorem exact_circle (hn : 4 ≤ n) (hd : labels n D) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : E → Ω → ℝ) (t : E → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q B : ℕ → ℕ → ℝ) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = ENNReal.ofReal (factor D q i))
    (h : Certificate n q B) (pq : ∀ i j, j < n → 0 ≤ q i j)
    (pB : ∀ i j, i < j → j < n → 0 ≤ B i j) (outer : q 0 (n-1) = 1) :
    (⨆ θ : {θ : E → ℝ // NullSignal (crosses D) θ}, μ (rejection (crosses D) Z t θ.val)) =
      if ∃ i, factor D q i = 0 then 1
      else 1 - ENNReal.ofReal ((∏ i, factor D q i) / B 0 (n-1)) := by
  rw [independent_null_envelope (crosses D) μ Z t (fun _ _ => Or.symm) (cross_irrefl D) hZ hind]
  simp_rw [hq]
  split
  · exact zero_envelope hd _ ‹_›
  rename_i nonzero
  have pos (i : E) : 0 < factor D q i :=
    lt_of_le_of_ne (pq _ _ ((hd _).mp ⟨i,rfl⟩).2.1) (fun e => nonzero ⟨i,e.symm⟩)
  exact positive_envelope D _ pos (optimal_retained hn hd h pq pB outer)

end SplitTest
