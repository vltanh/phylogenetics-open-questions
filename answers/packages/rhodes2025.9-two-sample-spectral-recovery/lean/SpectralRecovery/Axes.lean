module

public import SpectralRecovery.Windows
public import SpectralRecovery.SharedFilters

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Marked
noncomputable section
open scoped Classical

open MeasureTheory Sequence

variable {X Y R S : Finset ℝ} {f g : Sequence}

theorem denominator_positive (hpos : ∀ r ∈ R, 0 < r) (k : ℕ) : 0 < denominator R k :=
  Finset.prod_pos (fun _ hr => add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (hpos _ hr))

theorem one_fraction (x r : ℝ) (hx : x ∈ X) (hr : r ∈ R)
    (hp : 0 < r) :
    applyFactors (groupedFilters R.card X.toList)
      (fun k : ℕ => denominator R k * (x^k/((k:ℝ)+r))) = 0 := by
  let t : ExpTerm := ⟨x,1,(R.erase r).toList.map (fun a => (a,1))⟩
  have eq : (fun k : ℕ => denominator R k * (x^k/((k:ℝ)+r))) = t.value := by
    funext k
    rw [denominator,← Finset.prod_erase_mul _ _ hr]
    have h : (k:ℝ)+r ≠ 0 := ne_of_gt (by positivity)
    simp only [t,ExpTerm.value,List.map_map,Function.comp_def,one_mul,
      ← List.prod_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,add_comm _ (k:ℝ)]
    field_simp
  rw [eq]
  apply grouped_single
  · exact Finset.mem_toList.mpr hx
  simpa [t] using Finset.card_erase_lt_of_mem hr

theorem common_filter (hx : X ⊆ Y) (hr : R ⊆ S) (pos : ∀ r ∈ R, 0 < r)
    (h : Fractions X R f) :
    applyFactors (groupedFilters S.card Y.toList) (fun k => denominator S k * f k) = 0 := by
  induction h with
  | zero => simp only [Pi.zero_apply,mul_zero]; exact applyFactors_zero _
  | basis x r hx' hr' => exact one_fraction _ _ (hx hx') (hr hr') (pos _ hr')
  | add _ _ ih jh =>
      simp only [mul_add,applyFactors_add,ih,jh,Pi.zero_apply,add_zero]
      rfl
  | @scale c z _ ih =>
      rw [show (fun k => denominator S k * (c * z k)) = (fun k => c * (denominator S k*z k)) from funext fun k => mul_left_comm _ _ _]
      rw [applyFactors_smul,ih]
      funext k
      simp

/-- `thm:axis` A common denominator per distinct positive shift and one factor power per node determine the axis. -/
theorem axis_identification (hr : ∀ r ∈ R, 0 < r) (hs : ∀ r ∈ S, 0 < r)
    (h : Axis X R f) (j : Axis Y S g)
    (init : ∀ k < (X ∪ Y).card * (R ∪ S).card, f k = g k) : f = g := by
  let d := denominator (R ∪ S)
  let U := groupedFilters (R ∪ S).card (X ∪ Y).toList
  have a : applyFactors U (fun k => d k * f k) = 0 :=
    common_filter Finset.subset_union_left Finset.subset_union_left hr (axis_fractions hr h)
  have b : applyFactors U (fun k => d k * g k) = 0 :=
    common_filter Finset.subset_union_right Finset.subset_union_right hs (axis_fractions hs j)
  have eq : (fun k => d k*f k + -1*(d k*g k)) = (0 : Sequence) := by
    apply factors_zero_of_prefix U
    · rw [applyFactors_add,applyFactors_smul,a,b]
      funext k
      simp
    intro k hk
    rw [show U.length = (X ∪ Y).card*(R ∪ S).card by
      simp [U,grouped_length]] at hk
    simp [init k hk]
  funext k
  have hd : 0 < d k := denominator_positive (fun r h' =>
    (Finset.mem_union.mp h').elim (hr r) (hs r)) k
  apply mul_left_cancel₀ hd.ne'
  have v := congrFun eq k
  dsimp at v
  linarith

variable {ι : Type*} [Fintype ι]

/-- `thm:grid` Successive univariate extensions recover every mixed moment from a finite rectangular array. -/
theorem grid_identification (F G : (ι → ℕ) → ℝ) (A H : ℕ) (hf : Histories A H F)
    (hg : Histories A H G)
    (grid : ∀ m, (∀ i, m i < (2*A)*(2*H)) → F m = G m) : F = G := by
  have h (s : Finset ι) (m : ι → ℕ) (hm : ∀ i ∉ s, m i < (2*A)*(2*H)) : F m = G m := by
    induction s using Finset.induction_on generalizing m with
    | empty => exact grid m (fun i => hm i (Finset.notMem_empty i))
    | @insert i s _ ih =>
        obtain ⟨X,R,hx,hr,hpos,hu⟩ := hf i m
        obtain ⟨Y,S,hy,hs,hpos',hv⟩ := hg i m
        have h₁ := Finset.card_union_le X Y
        have h₂ := Finset.card_union_le R S
        have hle : (X ∪ Y).card*(R ∪ S).card ≤ (2*A)*(2*H) :=
          Nat.mul_le_mul (by omega) (by omega)
        have he := axis_identification hpos hpos' hu hv (by
          intro k hk
          apply ih
          intro j hj
          by_cases hn : j = i
          · subst j
            simpa using hk.trans_le hle
          rw [Function.update_of_ne hn]
          exact hm j (by simp [hn,hj]))
        simpa using congrFun he (m i)
  exact funext (fun m => h Finset.univ m (by simp))

end
end SpectralRecovery.Marked
