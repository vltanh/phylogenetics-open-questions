module
public import Polymorphism.Twins
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {B C : ℕ}

lemma pathIncrease (r : Rates) (kind : Similarity) {u : ℝ} (hu : 0 ≤ u) (le : B ≤ C) :
    Related (sync (whole B) (whole C)) (sharedPay r kind u) (sharedPay r kind u) := by
  intro x y h
  rcases x with ⟨A,n⟩|⟨⟩
  · obtain ⟨D,d,rfl⟩ := liveTarget _ _ _ _ h
    obtain ⟨cnt,va,vd,eq⟩ := syncSplit _ _ _ _ h
    have hb : n.val ≤ B := by omega
    have hc : n.val ≤ C := by omega
    have rel := beginSync (onward hb) (onward hc) A n D d rfl cnt.symm va vd eq
    have law := syncLaw (onward hb) (onward hc) (by simp [onward];omega)
    simp only [sharedPay,tick,← cnt]
    exact twinSim r hu law law _ _ (fun a b p z l q => pathCompare kind _ _ a z b l p q)
      _ _ rel rel
  unfold sharedPay
  apply twinSim r hu (deadSim _ _) (deadSim _ _) _ _ _ _ _ rfl rfl
  rintro _ z rfl _ w rfl
  exact (maskMono kind _ _ le_rfl z w).1

lemma pathLower (r : Rates) (kind : Similarity) {u : ℝ} (hu : 0 ≤ u) :
    Related (sync (whole B) (whole B)) (sharedPay r kind u) (separatePay r kind u) := by
  intro x y h
  rcases x with ⟨A,n⟩|⟨⟩
  · obtain ⟨D,d,rfl⟩ := liveTarget _ _ _ _ h
    obtain ⟨cnt,va,vd,eq⟩ := syncSplit _ _ _ _ h
    have hb : n.val ≤ B := by omega
    have left := beginSync (onward hb) (leftArm hb) A n D 0 rfl rfl va vd eq
    have right := beginSync (onward hb) (rightArm hb) A n D 0 rfl rfl va vd eq
    have a := syncLaw (onward hb) (leftArm hb) (by simp [onward,leftArm])
    have b := syncLaw (onward hb) (rightArm hb) (by simp [onward,rightArm])
    exact twinSim r hu a b _ _ (lowerTip kind _ hb) _ _ left right
  unfold sharedPay separatePay
  apply twinSim r hu (deadSim _ _) (deadSim _ _) _ _ _ _ _ rfl rfl
  rintro _ z rfl _ w rfl
  exact observedPos kind z w

lemma pathUpper (r : Rates) (kind : Similarity) {u : ℝ} (hu : 0 ≤ u) (le : 2*B ≤ C) :
    Related (sync (whole B) (whole C)) (separatePay r kind u) (sharedPay r kind u) := by
  intro x y h
  rcases x with ⟨A,n⟩|⟨⟩
  · obtain ⟨D,d,rfl⟩ := liveTarget _ _ _ _ h
    obtain ⟨cnt,va,vd,eq⟩ := syncSplit _ _ _ _ h
    have hb : n.val ≤ B := by omega
    have hc : n.val ≤ C := by omega
    have left := beginSync (leftArm hb) (onward hc) A 0 D d rfl cnt.symm va vd eq
    have right := beginSync (rightArm hb) (onward hc) A 0 D d rfl cnt.symm va vd eq
    have a := syncLaw (leftArm hb) (onward hc) (by simp [onward,leftArm];omega)
    have b := syncLaw (rightArm hb) (onward hc) (by simp [onward,rightArm];omega)
    simp only [sharedPay,tick,← cnt]
    exact twinSim r hu a b _ _ (upperTip kind hb _) _ _ left right
  unfold sharedPay separatePay
  apply twinSim r hu (deadSim _ _) (deadSim _ _) _ _ _ _ _ rfl rfl
  rintro _ z rfl _ w rfl
  exact (maskMono kind _ _ le_rfl z w).1

lemma avgBound {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℝ}
    (h : P ∈ Matrix.rowStochastic ℝ I) (x : I) (f : I → ℝ) (bound : ∀ y, f y ≤ 1) :
    avg P f x ≤ 1 := by
  calc
    _ ≤ ∑ y, P x y := sum_le_sum fun _ _ =>
      mul_le_of_le_one_right (Matrix.nonneg_of_mem_rowStochastic h) (bound _)
    _ = 1 := Matrix.sum_row_of_mem_rowStochastic h x

lemma pathBound (r : Rates) (kind : Similarity) (B : ℕ) {h u : ℝ} (hu : 0 ≤ u) (le : u ≤ h) :
    pathScore r kind B h u ≤ 1 := by
  apply avgBound (cleanOK r 0 hu)
  intro x
  apply avgBound (cleanOK r 0 (sub_nonneg.mpr le))
  intro a
  apply avgBound (cleanOK r 0 (sub_nonneg.mpr le))
  intro b
  exact (maskMono kind _ _ le_rfl a b).2.2

lemma pathMono (r : Rates) (kind : Similarity) {h u : ℝ} (hu : 0 ≤ u) (le : u ≤ h)
    (bound : B ≤ C) : pathScore r kind B h u ≤ pathScore r kind C h u := by
  exact simulate r (syncLaw (whole B) (whole C) (by simpa [whole] using bound)) hu _ _
    (pathIncrease r kind (sub_nonneg.mpr le) bound) _ _ (syncRoot B C)

lemma sandwich (r : Rates) (kind : Similarity) (B : ℕ) {h u : ℝ} (hu : 0 ≤ u) (le : u ≤ h) :
    pathScore r kind B h u ≤ truncatedScore r kind B h u ∧
      truncatedScore r kind B h u ≤ pathScore r kind (2*B) h u := by
  rw [perSegment]
  constructor
  · exact simulate r (syncLaw (whole B) (whole B) le_rfl) hu _ _
      (pathLower r kind (sub_nonneg.mpr le)) _ _ (syncRoot B B)
  exact simulate r (syncLaw (whole B) (whole (2*B)) (by simp [whole]; omega)) hu _ _
    (pathUpper r kind (sub_nonneg.mpr le) le_rfl) _ _ (syncRoot B (2*B))

def population (r : Rates) (kind : Similarity) (h u : ℝ) :=
  ⨆ n : ℕ, pathScore r kind n h u

lemma pathLimit (r : Rates) (kind : Similarity) {h u : ℝ} (hu : 0 ≤ u) (le : u ≤ h) :
    Tendsto (fun n => pathScore r kind n h u) atTop (𝓝 (population r kind h u)) := by
  apply tendsto_atTop_ciSup (fun _ _ h => pathMono r kind hu le h)
  exact ⟨1,fun _ ⟨n,eq⟩ => eq ▸ pathBound r kind n hu le⟩

lemma segmentLimit (r : Rates) (kind : Similarity) {h u : ℝ} (hu : 0 ≤ u) (le : u ≤ h) :
    Tendsto (fun n => truncatedScore r kind n h u) atTop (𝓝 (population r kind h u)) := by
  have lim := pathLimit r kind hu le
  have cofinal : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lim (lim.comp cofinal)
    (fun n => (sandwich r kind n hu le).1) (fun n => (sandwich r kind n hu le).2)

end Polymorphism
