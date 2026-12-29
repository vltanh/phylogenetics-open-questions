module

public import LogDetAnomalies.Switches

@[expose] public section

namespace LogDetAnomalies
open Finset Filter Topology

theorem hit_continuous {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (α : H → ℝ) (A : Draw H → List E) (V : Draw H → Finset E) (e : E) :
    Continuous (fun p : H → ℝ => hitMass (switchProb p α) A V e) := by
  apply continuous_finsetSum
  intro x _
  by_cases hx : e ∈ A x ∧ e ∈ V x
  · simp only [hx, switchProb]
    apply continuous_finsetProd
    intro h _
    unfold localLaw profile
    split_ifs <;> fun_prop
  · simp [hx]; exact continuous_const

theorem interior_gap {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (sp : canSplice α A C) (wit : witness α A B C) :
    ∃ (e : E) (p : H → ℝ), (∀ h, p h ∈ Set.Ioo (0:ℝ) 1) ∧
      hitMass (switchProb p α) (A ∘ firstSwitch) (B ∘ secondSwitch) e <
      hitMass (switchProb p α) (A ∘ firstSwitch) (C ∘ secondSwitch) e := by
  obtain ⟨e,p,hp,lt⟩ := face_gap α ha A B C sp wit
  let f (t : ℝ) (h : H) := (1-t) * p h + t/2
  have cf : Continuous f := by unfold f; fun_prop
  have zero : f 0 = p := by ext h; simp [f]
  let F (V : (H → Bool) → Finset E) (t : ℝ) :=
    hitMass (switchProb (f t) α) (A ∘ firstSwitch) (V ∘ secondSwitch) e
  have cts (V) : Continuous (F V) := (hit_continuous α _ _ _).comp cf
  have strict : F B 0 < F C 0 := by unfold F; rw [zero]; exact lt
  have nb : ∀ᶠ t in 𝓝[>] (0:ℝ), F B t < F C t :=
    (isOpen_lt (cts B) (cts C)).eventually_mem (x:=0) strict |>.filter_mono nhdsWithin_le_nhds
  have iv : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t,hbt,ht,ht'⟩ := (nb.and iv).exists
  refine ⟨e,f t,?_,hbt⟩
  intro h
  unfold f
  have hh := mul_nonneg (sub_nonneg.mpr ht'.le) (hp h).1
  have hh' := mul_le_mul_of_nonneg_left (hp h).2 (sub_nonneg.mpr ht'.le)
  constructor <;> linarith

theorem structure_iff {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (a b : E → ℝ) (s R z : ℝ) (hs : 0 < s) (hz : 0 < z)
    (he : ∀ e, 0 ≤ a e ∧ a e < b e ∧ b e ≤ R)
    (α : H → ℝ) (ha : ∀ h, α h ∈ Set.Icc (0:ℝ) 1)
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (hl : ∀ t, chronological a b R 0 (A t)) (hn : ∀ t, (A t).Nodup)
    (sp : canSplice α A C) :
    witness α A B C ↔
      ∃ (p : H → ℝ) (k : E → ℝ), (∀ h, p h ∈ Set.Ioo (0:ℝ) 1) ∧
        (∀ e, 0 < k e) ∧
        populationLogDet (meanValue a b k s (rootTransform s z R)
          (switchProb p α) (A ∘ firstSwitch) (C ∘ secondSwitch)) <
        populationLogDet (meanValue a b k s (rootTransform s z R)
          (switchProb p α) (A ∘ firstSwitch) (B ∘ secondSwitch)) := by
  obtain ⟨hO,hR⟩ := root_bounds (age:=R) hs hz
  have hw (p : H → ℝ) (hp : ∀ h, p h ∈ Set.Ioo (0:ℝ) 1) : Distribution (switchProb p α) :=
    switch_distribution p α (fun h => Set.Ioo_subset_Icc_self (hp h)) ha
  constructor
  · intro wit
    obtain ⟨e,p,hp,gap⟩ := interior_gap α ha A B C sp wit
    obtain ⟨ha',hab,hbr⟩ := he e
    obtain ⟨k,hk,rev⟩ := edge_reversal a b e s _ R hs ha' hab hbr hO hR.le _
      (hw p hp) _ _ _ (fun _ => hl _) (fun _ => hn _) gap
    exact ⟨p,k,hp,hk,rev⟩
  · rintro ⟨p,k,hp,hk,rev⟩
    by_contra bad
    refine (not_le.mpr rev) (mean_order a b k s _ R hs hk hO hR.le _ (hw p hp)
      _ _ _ (fun _ => hl _) ?_)
    intro x pos e hx hc
    by_contra he'
    exact bad ⟨x,switch_allowed p α x pos,e,hx,hc,he'⟩

theorem common_obstruction {E H : Type*} [DecidableEq E]
    (A : (H → Bool) → List E) (B C : (H → Bool) → Finset E)
    (absent : ∀ t, ∀ e ∈ A t, e ∈ C t → e ∈ B t) :
    ¬ witness (fun _ => 1) A B C := by
  rintro ⟨x,hx,e,hA,hC,hB⟩
  have eq : firstSwitch x = secondSwitch x := funext (fun h => hx h rfl)
  rw [eq] at hA
  exact hB (absent _ _ hA hC)

end LogDetAnomalies
