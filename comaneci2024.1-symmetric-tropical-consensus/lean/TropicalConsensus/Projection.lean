module

public import TropicalConsensus.Basic

@[expose] public section

namespace TropicalConsensus

open Finset Set

variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma exists_greatest_below (U : MaxPlusSet ι) (x : ι → ℝ) :
    ∃ g, IsGreatest {y | y ∈ U.carrier ∧ y ≤ x} g := by
  obtain ⟨u, hu⟩ := U.nonempty
  let a := shift u (-peak (fun i => u i - x i))
  have haU : a ∈ U.carrier := U.shift_mem hu _
  have hax : a ≤ x := by
    intro i
    have h := le_peak (fun i => u i - x i) i
    dsimp [a, shift]
    linarith
  let K : Set (ι → ℝ) := Icc a x ∩ U.carrier
  have hK : IsCompact K := isCompact_Icc.inter_right U.closed
  have hKne : K.Nonempty := ⟨a, ⟨⟨le_rfl, hax⟩, haU⟩⟩
  have hcont : Continuous (fun y : ι → ℝ => ∑ i, y i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  obtain ⟨g, hg, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  refine ⟨g, ⟨hg.2, hg.1.2⟩, ?_⟩
  intro y hy
  have hw : g ⊔ y ∈ K :=
    ⟨⟨le_trans hg.1.1 le_sup_left, sup_le hg.1.2 hy.2⟩, U.sup_mem hg.2 hy.1⟩
  have hsum : (∑ i, (g ⊔ y) i) ≤ ∑ i, g i := hmax hw
  intro i
  by_contra h
  have hi : g i < y i := lt_of_not_ge h
  have hlt : (∑ j, g j) < ∑ j, (g ⊔ y) j := by
    apply Finset.sum_lt_sum
    · intro j _; exact le_max_left _ _
    · exact ⟨i, mem_univ i, lt_of_lt_of_le hi (le_max_right _ _)⟩
  linarith

lemma project_spec (U : MaxPlusSet ι) (x : ι → ℝ) :
    IsGreatest {y | y ∈ U.carrier ∧ y ≤ x} (project U x) :=
  Classical.epsilon_spec (exists_greatest_below U x)

lemma project_mem (U : MaxPlusSet ι) (x : ι → ℝ) : project U x ∈ U.carrier :=
  (project_spec U x).1.1

lemma project_le (U : MaxPlusSet ι) (x : ι → ℝ) : project U x ≤ x :=
  (project_spec U x).1.2

lemma le_project (U : MaxPlusSet ι) {x y : ι → ℝ} (hy : y ∈ U.carrier) (hyx : y ≤ x) :
    y ≤ project U x := (project_spec U x).2 ⟨hy, hyx⟩

lemma project_mono (U : MaxPlusSet ι) {x y : ι → ℝ} (h : x ≤ y) :
    project U x ≤ project U y :=
  le_project U (project_mem U x) ((project_le U x).trans h)

lemma project_fixed (U : MaxPlusSet ι) {x : ι → ℝ} (hx : x ∈ U.carrier) :
    project U x = x := le_antisymm (project_le U x) (le_project U hx le_rfl)

lemma project_shift (U : MaxPlusSet ι) (x : ι → ℝ) (c : ℝ) :
    project U (shift x c) = shift (project U x) c := by
  apply le_antisymm
  · have hmem := U.shift_mem (project_mem U (shift x c)) (-c)
    have hle : shift (project U (shift x c)) (-c) ≤ x := by
      intro i
      have h := project_le U (shift x c) i
      dsimp [shift] at *
      linarith
    have h := le_project U hmem hle
    intro i
    have hi := h i
    dsimp [shift] at *
    linarith
  · apply le_project U (U.shift_mem (project_mem U x) c)
    intro i
    exact add_le_add (project_le U x i) le_rfl

lemma project_nonexpansive (U : MaxPlusSet ι) (x y : ι → ℝ) :
    tropicalDist (project U x) (project U y) ≤ tropicalDist x y := by
  have hxy : x ≤ shift y (peak (fun i => x i - y i)) := by
    intro i
    have h := le_peak (fun i => x i - y i) i
    dsimp [shift]
    linarith
  have hyx : y ≤ shift x (peak (fun i => y i - x i)) := by
    intro i
    have h := le_peak (fun i => y i - x i) i
    dsimp [shift]
    linarith
  have hp := project_mono U hxy
  have hq := project_mono U hyx
  rw [project_shift] at hp hq
  have h₁ : peak (fun i => project U x i - project U y i) ≤
      peak (fun i => x i - y i) := by
    apply peak_le
    intro i
    have h := hp i
    dsimp [shift] at h
    linarith
  have h₂ : peak (fun i => project U y i - project U x i) ≤
      peak (fun i => y i - x i) := by
    apply peak_le
    intro i
    have h := hq i
    dsimp [shift] at h
    linarith
  exact add_le_add h₁ h₂

variable {σ : Type*} [Fintype σ] [Nonempty σ]

lemma exists_fw (v : σ → ι → ℝ) : ∃ x, IsFW v x := by
  let C := loss v 0
  let R := 2 * C
  have hC : 0 ≤ C := loss_nonneg v 0
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let K : Set (ι → ℝ) := Icc (fun _ => -R) 0
  have h0 : (0 : ι → ℝ) ∈ K := ⟨fun _ => by simpa using neg_nonpos.mpr hR, le_rfl⟩
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc : IsCompact K).exists_isMinOn
    ⟨0, h0⟩ (continuous_loss v).continuousOn
  refine ⟨x, fun y => ?_⟩
  have hxC : loss v x ≤ C := hmin h0
  by_cases hy : loss v y ≤ C
  · let z := shift y (-peak y)
    have hzpeak : peak z = 0 := by dsimp [z]; rw [peak_shift]; ring
    have hzloss : loss v z = loss v y := loss_shift v y _
    obtain ⟨s⟩ := ‹Nonempty σ›
    have hdist : tropicalDist z 0 ≤ R := by
      have h := tropicalDist_triangle z (v s) 0
      have h₁ := tropicalDist_le_loss v z s
      have h₂ := tropicalDist_le_loss v 0 s
      rw [tropicalDist_comm (v s) 0] at h
      dsimp [R, C] at *
      linarith
    have hzK : z ∈ K := by
      constructor
      · intro i
        have h := le_peak (fun i => -z i) i
        have hd : tropicalDist z 0 = peak (fun i => -z i) := by
          simp [tropicalDist, hzpeak]
        rw [hd] at hdist
        dsimp
        linarith
      · intro i
        simpa [hzpeak] using le_peak z i
    simpa [hzloss] using hmin hzK
  · exact hxC.trans (le_of_lt (lt_of_not_ge hy))

noncomputable def fwSet (v : σ → ι → ℝ) : MaxPlusSet ι where
  carrier := {x | IsFW v x}
  nonempty := exists_fw v
  closed := isClosed_fw v
  sup_mem := fun hx hy => hx.sup hy
  shift_mem := fun hx c => hx.shift c

lemma greatestFW_spec (v : σ → ι → ℝ) :
    IsGreatest {x | IsFW v x ∧ x ≤ 0} (greatestFW v) :=
  Classical.epsilon_spec (exists_greatest_below (fwSet v) 0)

lemma project_fw (U : MaxPlusSet ι) (v : σ → ι → ℝ)
    (hv : ∀ s, v s ∈ U.carrier) {x : ι → ℝ} (hx : IsFW v x) :
    IsFW v (project U x) := by
  have h : loss v (project U x) ≤ loss v x := by
    apply Finset.sum_le_sum
    intro s _
    have hd := project_nonexpansive U x (v s)
    simpa [project_fixed U (hv s)] using hd
  intro y
  exact h.trans (hx y)

lemma consensus_spec (U : MaxPlusSet ι) (v : σ → ι → ℝ)
    (hv : ∀ s, v s ∈ U.carrier) :
    IsGreatest {x | x ∈ U.carrier ∧ IsFW v x ∧ x ≤ 0} (consensus U v) := by
  have hg := greatestFW_spec v
  refine ⟨⟨project_mem U _, project_fw U v hv hg.1.1,
    (project_le U _).trans hg.1.2⟩, ?_⟩
  intro y hy
  exact le_project U hy.1 (hg.2 hy.2)

end TropicalConsensus
