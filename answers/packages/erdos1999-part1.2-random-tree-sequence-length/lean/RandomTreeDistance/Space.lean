module
public import RandomTreeDistance.Weighted
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private def side (b : V) (S : Finset V) : Finset V :=
  if b ∈ S then S else Sᶜ

private def prefixEdges (T : WeightedTree V) (a b u : V) : Finset (Finset V) :=
  T.splits.filter fun S => a ∉ side b S ∧ u ∈ side b S

private theorem side_mem (b : V) (S : Finset V) : b ∈ side b S := by
  by_cases h : b ∈ S <;> simp [side,h]

private theorem side_inj (T : WeightedTree V) (b : V) {S R : Finset V}
    (hS : S ∈ T.splits) (hR : R ∈ T.splits) (eq : side b S = side b R) : S = R := by
  unfold side at eq
  split_ifs at eq
  · exact eq
  · exact (T.oriented R hR (eq ▸ hS)).elim
  · exact (T.oriented S hS (eq.symm ▸ hR)).elim
  · exact compl_injective eq

private theorem nested (T : WeightedTree V) (a b : V) {S R : Finset V}
    (hS : S ∈ T.splits) (hR : R ∈ T.splits) (as' : a ∉ side b S) (ar : a ∉ side b R) :
    side b S ⊆ side b R ∨ side b R ⊆ side b S := by
  have comp := T.compatible S hS R hR
  rw [sdiff_eq_inter_compl,sdiff_eq_inter_compl,inter_comm R Sᶜ,compl_union] at comp
  have arms :
      side b S ∩ side b R = ∅ ∨ side b S ∩ (side b R)ᶜ = ∅ ∨
      (side b S)ᶜ ∩ side b R = ∅ ∨ (side b S)ᶜ ∩ (side b R)ᶜ = ∅ := by
    unfold side
    split_ifs <;> try simp only [compl_compl]
    all_goals tauto
  rcases arms with h | h | h | h
  · exact (eq_empty_iff_forall_notMem.mp h b
      (mem_inter.mpr ⟨side_mem _ _,side_mem _ _⟩)).elim
  · left
    intro x hx
    by_contra no
    exact eq_empty_iff_forall_notMem.mp h x (mem_inter.mpr ⟨hx,mem_compl.mpr no⟩)
  · right
    intro x hx
    by_contra no
    exact eq_empty_iff_forall_notMem.mp h x (mem_inter.mpr ⟨mem_compl.mpr no,hx⟩)
  · exact (eq_empty_iff_forall_notMem.mp h a
      (mem_inter.mpr ⟨mem_compl.mpr as',mem_compl.mpr ar⟩)).elim

private theorem from_card (T : WeightedTree V) {a b v : V} {S R : Finset V}
    (hs : S ∈ prefixEdges T a b v) (hr : R ∈ prefixEdges T a b v)
    (le : (side b S).card ≤ (side b R).card) : side b S ⊆ side b R := by
  obtain ⟨hS,sa,_⟩ := mem_filter.mp hs
  obtain ⟨hR,ra,_⟩ := mem_filter.mp hr
  rcases nested T a b hS hR sa ra with sub | sub
  · exact sub
  · exact (eq_of_subset_of_card_le sub le).symm.subset

private theorem preceding (T : WeightedTree V) (a b v : V)
    (ne : (prefixEdges T a b v).Nonempty) :
    ∃ S ∈ prefixEdges T a b v, ∃ w : V, prefixEdges T a b w = (prefixEdges T a b v).erase S := by
  obtain ⟨S,hs,first⟩ := exists_min_image _ (fun S => (side b S).card) ne
  obtain ⟨hS,sa,sv⟩ := mem_filter.mp hs
  have gap : ∃ w ∉ side b S, ∀ R ∈ (prefixEdges T a b v).erase S, w ∈ side b R := by
    rcases ((prefixEdges T a b v).erase S).eq_empty_or_nonempty with emp | non
    · exact ⟨a,sa,by simp [emp]⟩
    obtain ⟨R,hr,second⟩ := exists_min_image _ (fun R => (side b R).card) non
    obtain ⟨diff,hr'⟩ := mem_erase.mp hr
    have inc := from_card T hs hr' (first R hr')
    have strict : side b S ⊂ side b R := by
      refine ⟨inc,fun back => diff ?_⟩
      exact side_inj T b (mem_filter.mp hr').1 hS (Subset.antisymm back inc)
    obtain ⟨w,wr,ws⟩ := exists_of_ssubset strict
    exact ⟨w,ws,fun U hu => from_card T hr' (mem_erase.mp hu).2 (second U hu) wr⟩
  obtain ⟨w,ws,inside⟩ := gap
  refine ⟨S,hs,w,?_⟩
  ext R
  constructor
  · intro hr
    obtain ⟨hR,ra,wr⟩ := mem_filter.mp hr
    have inc := (nested T a b hS hR sa ra).resolve_right (fun sub => ws (sub wr))
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hR,ra,inc sv⟩⟩
    rintro rfl
    exact ws wr
  · intro hr
    obtain ⟨hR,ra,_⟩ := mem_filter.mp (mem_erase.mp hr).2
    exact mem_filter.mpr ⟨hR,ra,inside R hr⟩

private theorem attachment_sum (T : WeightedTree V) (a b v : V) :
    T.attachment a b v = ∑ S ∈ prefixEdges T a b v, T.length S := by
  unfold WeightedTree.attachment WeightedTree.distance prefixEdges
  rw [← sum_add_distrib,← sum_sub_distrib,sum_div,sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hv : v ∈ S <;>
    simp [side,ha,hb,hv]

private theorem self_dist (T : WeightedTree V) (a : V) : T.distance a a = 0 := by
  simp [WeightedTree.distance]

private theorem distance_swap (T : WeightedTree V) (a b : V) : T.distance a b = T.distance b a := by
  simp [WeightedTree.distance,iff_comm]

private theorem distance_tri (T : WeightedTree V) (a b c : V) :
    T.distance a c ≤ T.distance a b + T.distance b c := by
  unfold WeightedTree.distance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S hs
  have hp := (T.positive _ hs).le
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    simp [ha,hb,hc] <;> linarith

private theorem projected (T : WeightedTree V) (a b v w : V) :
    T.attachment a b v - T.attachment a b w ≤ T.distance v w := by
  unfold WeightedTree.attachment
  have tri := distance_tri T a w v
  rw [distance_swap T w v] at tri
  linarith only [tri,distance_tri T b v w]

private theorem approximate (T : WeightedTree V) (a b : V) (hab : a ≠ b) (B t : ℝ)
    (hbound : ∀ S ∈ T.splits, T.length S ≤ B) (ht : 0 < t) (lim : t ≤ T.distance a b) :
    ∃ v, t ≤ T.attachment a b v ∧ T.attachment a b v ≤ t+B := by
  let A := (univ.erase a).filter (fun v => t ≤ T.attachment a b v)
  have mem : b ∈ A := by
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hab.symm,mem_univ b⟩,?_⟩
    rw [WeightedTree.attachment,self_dist]
    linarith only [lim]
  obtain ⟨v,hv,least⟩ := exists_min_image _ (T.attachment a b) ⟨b,mem⟩
  have low := (mem_filter.mp hv).2
  have ne : (prefixEdges T a b v).Nonempty := by
    by_contra! empty
    rw [attachment_sum,empty,sum_empty] at low
    exact ht.not_ge low
  obtain ⟨S,hs,w,eq⟩ := preceding T a b v ne
  have step : T.attachment a b w + T.length S = T.attachment a b v := by
    rw [attachment_sum,attachment_sum,eq,sum_erase_add _ _ hs]
  have hS := (mem_filter.mp hs).1
  refine ⟨v,low,?_⟩
  by_contra! big
  have bound : t ≤ T.attachment a b w := by linarith only [step,big,hbound S hS]
  have diff : w ≠ a := by
    intro eq
    rw [eq,WeightedTree.attachment,self_dist,distance_swap T b a] at bound
    linarith only [bound,ht]
  have win : w ∈ A := mem_filter.mpr ⟨mem_erase.mpr ⟨diff,mem_univ w⟩,bound⟩
  linarith only [step,least w win,T.positive S hS]

theorem spacedLeaves {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (a b : V) (m : ℕ) (B s : ℝ)
    (hm : 0 < m) (hab : a ≠ b)
    (hd : T.distance a b = T.diameter) (hs : s ≤ T.diameter)
    (hB : 0 < B) (hstep : B < s / (2 * m + 2))
    (hbound : ∀ S ∈ T.splits, T.length S ≤ B) :
    ∃ u : Fin m → V, ∀ i : Fin m,
      let q := s / (2 * m + 2)
      ((i.val : ℝ) + 1) * q ≤ T.attachment a b (u i) ∧
      T.attachment a b (u i) ≤ ((i.val : ℝ) + 1) * q + B ∧
      T.diameter - s / 2 - B ≤ T.distance (u i) b ∧
      ∀ j : Fin m, i ≠ j → q - B ≤ T.distance (u i) (u j) := by
  let q := s / (2 * m + 2)
  have hq : 0 < q := hB.trans hstep
  have eq : (2*(m:ℝ)+2)*q = s := mul_div_cancel₀ _ (by positivity)
  have hs' : 0 < s := by
    linarith only [eq,hq,mul_pos (Nat.cast_pos.mpr hm : (0:ℝ) < m) hq]
  let pos := fun i : Fin m => ((i.val:ℝ)+1)*q
  have cap (i : Fin m) : pos i ≤ s/2 := by
    have le : (i.val:ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    unfold pos
    linarith only [mul_le_mul_of_nonneg_right le hq.le,eq,hq]
  have near (i : Fin m) : ∃ v, pos i ≤ T.attachment a b v ∧ T.attachment a b v ≤ pos i+B := by
    apply approximate T a b hab B _ hbound (by unfold pos; positivity)
    linarith only [cap i,hs',hs,hd]
  choose u lo hi using near
  have spread (i j : Fin m) (lt : i < j) :
      q - B ≤ T.distance (u i) (u j) := by
    have step : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast lt
    have gap : pos i + q ≤ pos j := by
      unfold pos
      linarith only [mul_le_mul_of_nonneg_right step hq.le]
    rw [distance_swap]
    linarith only [gap,hi i,lo j,projected T a b (u j) (u i)]
  refine ⟨u,fun i => ⟨lo i,hi i,?_,?_⟩⟩
  · have tri := distance_tri T a (u i) b
    have upper := hi i
    rw [WeightedTree.attachment,distance_swap T b (u i)] at upper
    linarith only [tri,hd,upper,cap i]
  · intro j ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact spread i j h
    · rw [distance_swap]
      exact spread j i h

end RandomTreeDistance
