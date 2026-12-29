module
public import BNNICertificates.Scores
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

theorem pairAlternative (n : ℕ) (T W : Topology) (_hT : binary n T) (hW : binary n W) :
    (∀ ℓ : Side → ℝ, (∀ s ∈ T, 0 < ℓ s) →
      ∃ V, step n (trueDistance T ℓ (fun _ => 0)) W V) ↔
    ∃ moves : List Topology, ∃ m : ℝ, 0 < m ∧ certificate n T W moves m := by
  constructor
  · intro improve
    let A := fun (V : Topology) (s : Side) => scaled n W s - scaled n V s
    let b := fun V => ∑ s ∈ T, (A V s : ℝ)
    let N := («universe» n).powerset.powerset.filter (neighbor n W)
    have nb (V) : V ∈ N ↔ neighbor n W V := by
      refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
      exact mem_powerset.mpr fun s hs => mem_powerset.mpr (h.2.1.2.2.1 s hs).1
    let P := fun l : List Topology => ∀ i ∈ l, neighbor n W i
    let K : ℝ := 2^n
    have pos : 0 < K := by unfold K; positivity
    have coeff (V) (hv : neighbor n W V) (s : Side) :
        (A V s : ℝ) = K * gain n W V (cut s) := by
      simp only [A,Int.cast_sub,scaled_score hW,scaled_score hv.2.1,K,gain,mul_sub]
    have eq (l) (hl : P l) (s : Side) : (Elim.coeff A l s : ℝ) =
        K * (l.map (fun V => gain n W V (cut s))).sum := by
      rw [Elim.coeff,Int.cast_list_sum,List.map_map,← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun V hv => coeff V (hl V hv) s
    by_contra fail
    have none : ∀ l, P l → (∀ j ∈ T, 0 ≤ Elim.coeff A l j) → (l.map b).sum ≤ 0 := by
      intro l hl le
      by_contra! gt
      have hn : l ≠ [] := by rintro rfl; simp at gt
      let g := fun s => (l.map (fun V => gain n W V (cut s))).sum
      have gl (s) (hs : s ∈ T) : 0 ≤ g s := by
        have z : (0 : ℝ) ≤ (Elim.coeff A l s : ℝ) := by exact_mod_cast le s hs
        rw [eq l hl s] at z
        exact nonneg_of_mul_nonneg_right z pos
      have bp : (l.map b).sum = K * ∑ s ∈ T, g s := by
        unfold b
        rw [list_exchange,mul_sum]
        refine sum_congr rfl fun s hs => ?_
        rw [← eq l hl s,Elim.coeff,Int.cast_list_sum,List.map_map]
        rfl
      rw [bp] at gt
      have lp : 0 < (l.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hn
      refine fail ⟨l,(∑ s ∈ T, g s) / l.length,
        div_pos (pos_of_mul_pos_right gt pos.le) lp,hn,hl,gl,?_⟩
      rw [div_mul_cancel₀ _ lp.ne']
    have initial : ∀ l ∈ N.image (fun V => [V]), P l := by
      intro l hl
      obtain ⟨V,hv,rfl⟩ := mem_image.mp hl
      simpa [P] using (nb V).mp hv
    have closed : ∀ l k u v, P l → P k → P (Elim.combine l k u v) := by
      intro l k u v hl hk x hx
      rcases List.mem_append.mp hx with h|h
      · exact hl x (Elim.copies_mem _ h)
      exact hk x (Elim.copies_mem _ h)
    obtain ⟨x,hx,feas⟩ := Elim.eliminate A b T _ P initial closed none
    obtain ⟨V,hv,lt⟩ := improve (fun s => 1 + x s) (fun s _ => by linarith [hx s])
    have h := feas [V] (mem_image_of_mem (fun V => [V]) ((nb V).mpr hv))
    have good : K * gain n W V (trueDistance T (fun s => 1 + x s) (fun _ => 0)) ≤ 0 := by
      simp only [Elim.total,Elim.coeff,List.map_singleton,List.sum_singleton,b,← sum_add_distrib] at h
      rw [exact_gain,mul_sum]
      apply le_of_eq_of_le _ h
      apply sum_congr rfl
      intro s _
      rw [coeff V hv]
      ring
    exact (mul_pos pos (sub_pos.mpr lt)).not_ge good
  rintro ⟨l,m,hm,c⟩ ℓ hl
  have nt : T.Nonempty := by
    by_contra e
    have h := c.2.2.2
    rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at h
    have pos : 0 < (l.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr c.1
    exact (mul_pos hm pos).not_ge h
  obtain ⟨s,hs,le⟩ := exists_min_image _ ℓ nt
  obtain ⟨V,hv,gt⟩ := certificate_move n T W l m _ c (hl _ hs).le ℓ le
  exact ⟨V,c.2.1 _ hv, sub_pos.mp ((mul_pos (hl _ hs) hm).trans_le gt)⟩

end BNNICertificates
