module

public import DSelection.BoundsDefs
public import DSelection.Directional

@[expose] public section
namespace DSelection
open Finset

theorem shares (c : PatternCounts) :
    plusShare c + minusShare c = observed c ∧
    report id c = 2 * plusShare c - observed c := by
  by_cases h : c.1 + c.2 = 0
  · simp only [report,observed,h,↓reduceIte,plusShare,minusShare, ← Nat.cast_add]
    norm_num
  have ne : (c.1:ℝ) + c.2 ≠ 0 := by exact_mod_cast h
  simp only [report,observed,h,↓reduceIte,plusShare,minusShare,id_eq,ratioPayoff]
  constructor <;> field_simp
  ring

lemma share_bound (x y n : ℕ) (size : x+y ≤ n) :
    0 ≤ (x:ℝ)/(x+y:ℝ) ∧ (x:ℝ)/(x+y:ℝ) ≤ x ∧ (x:ℝ) ≤ n * ((x:ℝ)/(x+y:ℝ)) := by
  by_cases h : x+y = 0
  · simp [show x=0 by omega]
  have pos : 0 < (x:ℝ)+y := by exact_mod_cast Nat.pos_of_ne_zero h
  have lo : 1 ≤ (x:ℝ)+y := by exact_mod_cast (show 1 ≤ x+y by omega)
  have hi : (x:ℝ)+y ≤ n := by exact_mod_cast size
  refine ⟨by positivity, (div_le_iff₀ pos).mpr ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) x)]
  · rw [← mul_div_assoc,le_div_iff₀ pos]
    nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) x)]

theorem panel_bound {S : Type*} [Fintype S] (n : ℕ) (a b Z r : ℝ)
    (p : S → ℝ) (C : S → PatternCounts) (h : panelMoments n a b Z r p C)
    (pos : 0 < Z) :
    feasible n a b Z r ∧ conditional p C id = 2*r/Z - 1 := by
  obtain ⟨hp,size,ea,eb,ez,er⟩ := h
  have zle : Z ≤ 1 := by
    rw [← ez, ← hp.2]
    apply sum_le_sum
    intro x _
    simp only [Function.comp_apply,observed]
    split <;> simp [hp.1 x]
  have em : avg p (minusShare ∘ C) = Z-r := by
    rw [← ez, ← er, ← one_mul (avg p (plusShare ∘ C)), ← avg_center]
    congr 1
    funext x
    simp only [Function.comp_apply]
    linarith [(shares (C x)).1]
  have ab (x) : 0 ≤ plusShare (C x) ∧ plusShare (C x) ≤ (C x).1 ∧
      ((C x).1:ℝ) ≤ n * plusShare (C x) :=
    share_bound _ _ _ (size x)
  have bb (x) : 0 ≤ minusShare (C x) ∧ minusShare (C x) ≤ (C x).2 ∧
      ((C x).2:ℝ) ≤ n * minusShare (C x) := by
    simpa only [minusShare,add_comm ((C x).2:ℝ)] using
      share_bound (C x).2 (C x).1 n (by rw [add_comm]; exact size x)
  have rn : 0 ≤ r := er ▸ sum_nonneg (fun x _ => mul_nonneg (hp.1 x) (ab x).1)
  have mn : 0 ≤ Z-r := by
    rw [← em]
    exact sum_nonneg (fun x _ => mul_nonneg (hp.1 x) (bb x).1)
  have sc (f : S → ℝ) : avg p (fun x => n * f x) = n * avg p f := by
    simp only [avg,mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  refine ⟨⟨pos,zle,rn,sub_nonneg.mp mn,?_,?_,?_,?_⟩,?_⟩
  · rw [← er, ← ea]
    exact avg_mono p _ _ hp.1 (fun x => (ab x).2.1)
  · rw [← er, ← ea, ← sc]
    exact avg_mono p _ _ hp.1 (fun x => (ab x).2.2)
  · rw [← em, ← eb]
    exact avg_mono p _ _ hp.1 (fun x => (bb x).2.1)
  · rw [← em, ← eb, ← sc]
    exact avg_mono p _ _ hp.1 (fun x => (bb x).2.2)
  · have eq : avg p (report id ∘ C) = 2*r-Z := by
      rw [← er, ← ez]
      simp only [avg,Function.comp_apply,fun x => (shares (C x)).2,mul_sub,
        sum_sub_distrib, mul_sum]
      congr 1
      apply sum_congr rfl
      intro x _
      ring
    rw [conditional,eq,ez]
    field_simp


theorem sharp_panel (n : ℕ) (size : 1 ≤ n) (a b Z r : ℝ) (h : feasible n a b Z r) :
    panelMoments n a b Z r (endpointMass n a b Z r) (endpoints n) := by
  obtain ⟨_,zle,r0,rz,alo,ahi,blo,bhi⟩ := h
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ne : n ≠ 0 := by omega
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast size
  have gap (u v : ℝ) (un : 0 ≤ u) (lo : u ≤ v) (hi : v ≤ n*u) :
      0 ≤ (v-u)/(n-1:ℝ) ∧ 0 ≤ u - (v-u)/(n-1:ℝ) ∧
        u - (v-u)/(n-1:ℝ) + n*((v-u)/(n-1:ℝ)) = v := by
    rcases n1.eq_or_lt with e|e
    · rw [← e] at hi ⊢
      simp only [sub_self,div_zero,sub_zero,mul_zero,add_zero]
      exact ⟨le_rfl,un,by linarith⟩
    have pos : 0 < (n:ℝ)-1 := sub_pos.mpr e
    refine ⟨div_nonneg (sub_nonneg.mpr lo) pos.le,sub_nonneg.mpr ((div_le_iff₀ pos).mpr ?_),?_⟩
    · nlinarith
    · field_simp
      ring
  obtain ⟨a0,a1,ae⟩ := gap r a r0 alo ahi
  obtain ⟨b0,b1,be⟩ := gap (Z-r) b (sub_nonneg.mpr rz) blo bhi
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [endpointMass] <;> first | assumption | linarith
  · norm_num [Fin.sum_univ_succ,endpointMass]
    ring
  · intro i
    fin_cases i <;> norm_num [endpoints] <;> omega
  · norm_num [avg,Fin.sum_univ_succ,endpoints,endpointMass]
    linarith
  · norm_num [avg,Fin.sum_univ_succ,endpoints,endpointMass]
    linarith
  · norm_num [avg,Fin.sum_univ_succ,endpoints,endpointMass,observed,ne]
    ring
  · norm_num [avg,Fin.sum_univ_succ,endpoints,endpointMass,plusShare,np.ne']

theorem attainable_panel (n : ℕ) (size : 1 ≤ n) (a b Z r : ℝ) (pos : 0 < Z) :
    (∃ p : Fin 5 → ℝ, ∃ C : Fin 5 → PatternCounts, panelMoments n a b Z r p C) ↔
      feasible n a b Z r := by
  constructor
  · rintro ⟨p,C,h⟩
    exact (panel_bound n a b Z r p C h pos).1
  · intro h
    exact ⟨_,_,sharp_panel n size a b Z r h⟩

end DSelection
