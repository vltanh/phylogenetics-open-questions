module

public import StickyStar.CutDefs
public import StickyStar.Population

@[expose] public section
namespace StickyStar
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

variable {I : Type*} [Fintype I]

private theorem cut_identity {x y z u b : ℝ} (hu : b < u)
    (hx : x ≠ u → x ≤ b) (hy : y ≠ u → y ≤ b) (hz : z ≠ u → z ≤ b) :
    z - min x y = min b z - min (min b x) (min b y) +
      (u-b)*((if z = u then (1:ℝ) else 0) -
      min (if x = u then 1 else 0) (if y = u then 1 else 0)) := by
  by_cases e : z = u
  · rw [e,ite_eq_left rfl,min_eq_left hu.le]
    split_ifs <;> simp only [min_def] <;> split_ifs <;> grind
  · rw [ite_eq_right e,min_eq_right (hz e)]
    split_ifs <;> simp only [min_def] <;> split_ifs <;> grind

theorem cut_suffices [Nontrivial X] (w : I → ℝ) (f : I → Frame X)
    (h : ∀ A ∈ properCuts X, 0 < supportScore w f (cutArray A)) :
    ∀ v : Array X, Symmetric v → 0 < oscillation v → 0 < supportScore w f v := by
  classical
  suffices main : ∀ s : Finset ℝ, ∀ v : Array X, Symmetric v →
      (∀ a b, a ≠ b → v a b ∈ s) → 0 < oscillation v → 0 < supportScore w f v by
    intro v hv
    exact main ((coords X).image (fun p => v p.1 p.2)) v hv
      (fun a b hab => mem_image.mpr ⟨(a,b),by simp [coords,hab],rfl⟩)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro v hv mem hr
    obtain ⟨⟨⟨i,j⟩,ij⟩,top⟩ := fmax_attained (fun p : Edge X => v p.1.1 p.1.2)
    obtain ⟨⟨⟨k,l⟩,kl⟩,bot⟩ := fmin_attained (fun p : Edge X => v p.1.1 p.1.2)
    change i ≠ j at ij
    change k ≠ l at kl
    unfold oscillation at hr
    rw [top,bot] at hr
    have ne : v k l ≠ v i j := (sub_pos.mp hr).ne
    let u := v i j
    have e : u ∈ s := mem _ _ ij
    let s' := (s.erase u).filter (· < u)
    have ns : s'.Nonempty :=
      ⟨v k l, mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem _ _ kl⟩,sub_pos.mp hr⟩⟩
    let b := s'.max' ns
    have mb : b ∈ s' := max'_mem s' ns
    have hu : b < u := (mem_filter.mp mb).2
    have cap (x y : X) (xy : x ≠ y) (hn : v x y ≠ u) : v x y ∈ s' := by
      have ht := le_fmax (fun p : Edge X => v p.1.1 p.1.2) ⟨(x,y),xy⟩
      rw [top] at ht
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hn,mem _ _ xy⟩,lt_of_le_of_ne ht hn⟩
    have below (x y : X) (xy : x ≠ y) (hn : v x y ≠ u) : v x y ≤ b :=
      le_max' _ _ (cap _ _ xy hn)
    let A := (coords X).filter (fun p => v p.1 p.2 = u)
    have hs : Symmetric (cutArray A) := by
      intro x y
      simp [cutArray,A,coords,hv y x,ne_comm]
    have ha : A ∈ properCuts X := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_,?_,hs⟩
      · exact ⟨(i,j),by simp [A,coords,u,ij]⟩
      · exact ⟨(k,l),by simp [A,coords,u,kl,ne]⟩
    let g := fun x y => min b (v x y)
    have level : supportScore w f v =
        supportScore w f g + (u-b)*supportScore w f (cutArray A) := by
      unfold supportScore
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      obtain ⟨r,t,z⟩ := frame_active (f a)
      simp only [localSupport,cutArray,A,mem_filter,coords,mem_univ,true_and,g]
      simp only [and_iff_right r,and_iff_right t,and_iff_right z]
      rw [cut_identity hu (below _ _ r) (below _ _ t) (below _ _ z)]
      ring
    have hg : 0 ≤ supportScore w f g := by
      rcases (oscillation_nonneg g).eq_or_lt with hz|hp
      · obtain ⟨c,hc⟩ := (oscillation_zero_iff g).mp hz.symm
        unfold supportScore
        apply sum_nonneg
        intro a _
        obtain ⟨r,t,z⟩ := frame_active (f a)
        simp [localSupport,hc _ _ r,hc _ _ t,hc _ _ z]
      · apply le_of_lt
        refine ih s' (Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset e))
          g (fun x y => by simp [g,hv x y]) ?_ hp
        intro x y xy
        by_cases he : v x y = u
        · simpa [g,he,min_eq_left hu.le] using mb
        · simpa [g,min_eq_right (below _ _ xy he)] using cap _ _ xy he
    rw [level]
    exact add_pos_of_nonneg_of_pos hg (mul_pos (sub_pos.mpr hu) (h A ha))

end
end StickyStar
