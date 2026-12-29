module

public import RateMoment.Separation

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

theorem represented_identified {d : ℕ} {h : ℝ → ℝ} (hr : represented d h) :
    identified d h := by
  obtain ⟨L,hL⟩ := hr
  have formula {ι : Type} [Fintype ι] (w r : ι → ℝ) (hw : supported w r) :
      average w r h = L (∑ i, w i • probes d (r i)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    rcases (hw.1 i).eq_or_lt with h0 | hp
    · rw [← h0,zero_mul,zero_mul]
    · rw [hL (r i) (hw.2.2 i hp)]
  intro ι κ _ _ w r v s u t hw hv _ _ hm ht
  rw [formula _ _ hw,formula _ _ hv]
  congr 1
  apply Prod.ext
  · funext i
    simpa [probes,Prod.fst_sum,Finset.sum_apply,moment,average] using hm i.val (Nat.le_of_lt_succ i.isLt)
  · have h4 : laplace w r 4 = laplace v s 4 :=
      (tripod_iff _ _ _ _ _ _ hw.2.1 hv.2.1).mp ht 0
    simpa [probes,Prod.snd_sum,laplace,average] using h4

/-- `thm:feature` Uniformly identified expectations on finite positive mixtures. -/
theorem identified_iff (d : ℕ) (h : ℝ → ℝ) : identified d h ↔ represented d h :=
  ⟨fun hh => represented_of_annihilates (identified_annihilates hh),represented_identified⟩

/-- `thm:feature` The characterization persists with fixed mean and a second-moment cap. -/
theorem identified_capped_iff (d : ℕ) (hd : 1 ≤ d) {M : ℝ} (hM : 1 < M)
    (h : ℝ → ℝ) : identifiedCapped d M h ↔ represented d h := by
  refine ⟨fun hh => represented_of_annihilates (capped_annihilates hd hM hh),?_⟩
  intro hh ι κ _ _ μ ν u t hp hq _ _ hu ht hm hf
  exact represented_identified hh _ _ _ _ _ _ (positive_supported μ hp)
    (positive_supported ν hq) hu ht hm hf

/-- `cor:fixed` The fixed sister-pair transform is the only universally identified positive node. -/
theorem laplace_feature_iff (d : ℕ) {t : ℝ} (ht : 0 < t) :
    identified d (fun x => Real.exp (-t*x)) ↔ t = 4 := by
  constructor
  · intro hh
    by_contra he
    let v : Fin 2 → ℝ := ![4,t]
    let q := contrastWeight d (1/2) v 1
    let y : (Axes d (Fin 2) → Bool) → ℝ := gridRate (1/2)
    have hδ : 0 < (1/2 : ℝ) := by norm_num
    have hy (i : Axes d (Fin 2) → Bool) : 0 < y i :=
      lt_of_lt_of_le (by norm_num) (grid_bounds hδ i).1
    have hv : ∀ i, 0 < v i := by intro i; fin_cases i <;> norm_num [v,ht]
    have hi : Function.Injective v := by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [v,he,Ne.symm he]
    have h4 : laplace q y 4 = 0 := response_off d hδ v (show (0 : Fin 2) ≠ 1 by decide)
    exact response_nonzero d hδ v hv hi 1
      (fixed_annihilator (identified_annihilates hh) q y hy (fun _ hk => signed_moment _ _ _ hk) h4)
  · intro he ι κ _ _ w r v s u y hw hv _ _ _ htrip
    rw [he]
    exact (tripod_iff _ _ _ _ _ _ hw.2.1 hv.2.1).mp htrip 0

end RateMoment
