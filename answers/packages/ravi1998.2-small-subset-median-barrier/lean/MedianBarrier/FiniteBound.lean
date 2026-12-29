module

public import MedianBarrier.SharpDefs
public import MedianBarrier.UpperBound

@[expose] public section
namespace MedianBarrier

noncomputable section

open Finset

theorem light_subset {n p : ℕ} (h : p ≤ n) (f : Fin n → ℕ) :
    ∃ S : Finset (Fin n), S.card = p ∧ n * (∑ i ∈ S, f i) ≤ p * ∑ i, f i := by
  have he : (univ.powersetCard p : Finset (Finset (Fin n))).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using h)
  obtain ⟨S,hs,hm⟩ := exists_min_image _ (fun S => ∑ i ∈ S, f i) he
  have hc := (mem_powersetCard.mp hs).2
  have hpair (i) (hi : i ∈ S) (j) (hj : j ∈ Sᶜ) : f i ≤ f j := by
    have hj' : j ∉ S.erase i := fun h' => mem_compl.mp hj (mem_erase.mp h').2
    have he' : insert j (S.erase i) ∈ univ.powersetCard p := by
      apply mem_powersetCard.mpr
      refine ⟨subset_univ _,?_⟩
      rw [card_insert_of_notMem hj',← hc,card_erase_add_one hi]
    have h' := hm _ he'
    rw [sum_insert hj',← add_sum_erase _ _ hi] at h'
    exact Nat.le_of_add_le_add_right h'
  have hsum := sum_le_sum (s := S) (fun i hi => sum_le_sum (s := Sᶜ) (hpair i hi))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_compl,Fintype.card_fin,hc,← mul_sum] at hsum
  refine ⟨_,hc,?_⟩
  rw [← sum_add_sum_compl S f,mul_add]
  calc
    n * (∑ i ∈ S, f i) = (p + (n-p)) * ∑ i ∈ S, f i := by rw [Nat.add_sub_of_le h]
    _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_left hsum _

theorem subset_triangle {α : Type*} {n p : ℕ} (d : α → α → ℕ) (hd : IsMetricScoring d)
    (l : Fin n → α) (x z : α) (S : Finset (Fin n)) (hc : S.card = p)
    (h : MetricMedian d l S z) :
    p*d z x ≤ 2 * ∑ i ∈ S, d x (l i) ∧
      metricStarCost d l z + (∑ i ∈ S, d x (l i)) ≤
        metricStarCost d l x + (n-p)*d z x + ∑ i ∈ S, d z (l i) := by
  have h₁ := sum_le_sum (s := S) (fun i _ => hd.2.2.2 z (l i) x)
  have h₂ := sum_le_sum (s := Sᶜ) (fun i _ => hd.2.2.2 z x (l i))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,hc,sum_add_distrib] at h₁
  have hsymm (i) : d (l i) x = d x (l i) := hd.2.1 _ _
  simp_rw [hsymm] at h₁
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,hc,card_compl,Fintype.card_fin,sum_add_distrib] at h₂
  unfold metricStarCost
  have h₃ := sum_add_sum_compl S (fun i => d z (l i))
  have h₄ := sum_add_sum_compl S (fun i => d x (l i))
  have h₅ := h x
  omega

theorem subset_bound {α : Type*} {n p : ℕ} (d : α → α → ℕ) (hd : IsMetricScoring d)
    (l : Fin n → α) (x z : α) (S : Finset (Fin n)) (hc : S.card = p) (hp : 0 < p)
    (h : MetricMedian d l S z)
    (hl : n * (∑ i ∈ S, d x (l i)) ≤ p * metricStarCost d l x) :
    n * metricStarCost d l z ≤ (n+2*(n-p))*metricStarCost d l x ∧
      (n * metricStarCost d l z = (n+2*(n-p))*metricStarCost d l x →
        MetricMedian d l S x) := by
  obtain ⟨ha,hb⟩ := subset_triangle d hd l x z S hc h
  have hc' := card_le_univ S
  rw [Fintype.card_fin,hc] at hc'
  have hg : n * d z x ≤ 2 * metricStarCost d l x := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      p * (n * d z x) = n * (p * d z x) := by ring
      _ ≤ n * (2 * ∑ i ∈ S, d x (l i)) := Nat.mul_le_mul_left _ ha
      _ = 2 * (n * ∑ i ∈ S, d x (l i)) := by ring
      _ ≤ 2 * (p * metricStarCost d l x) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  have hupper : n * (metricStarCost d l x + (n-p)*d z x) ≤
      (n+2*(n-p))*metricStarCost d l x := by
    calc
      _ = n * metricStarCost d l x + (n-p)*(n*d z x) := by ring
      _ ≤ n * metricStarCost d l x + (n-p)*(2*metricStarCost d l x) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _
      _ = _ := by ring
  have h' := h x
  refine ⟨le_trans (Nat.mul_le_mul_left _ (show metricStarCost d l z ≤
    metricStarCost d l x + (n-p)*d z x by omega)) hupper,fun he y => ?_⟩
  have he' : metricStarCost d l x + (n-p)*d z x ≤ metricStarCost d l z :=
    Nat.le_of_mul_le_mul_left (hupper.trans he.ge) (by omega)
  have hy := h y
  omega

theorem representative_bound {α : Type*} {n p : ℕ} (d : α → α → ℕ)
    (hd : IsMetricScoring d) (l : Fin n → α) (x : α) (hp : 0 < p) (hn : p ≤ n)
    (allowed : α → Prop) (h : RepresentativePool d l p allowed) :
    ∃ z, allowed z ∧ n * metricStarCost d l z ≤ finiteBound n p * metricStarCost d l x := by
  unfold finiteBound
  by_cases hle : 2*(n-1) ≤ n+2*(n-p)
  · rw [min_eq_left hle]
    obtain ⟨i,hi⟩ := star_medoid_upper d hd l x (by omega)
    exact ⟨l i,h.1 i,hi⟩
  · rw [min_eq_right (le_of_not_ge hle)]
    obtain ⟨S,hc,hl⟩ := light_subset hn (fun i => d x (l i))
    obtain ⟨z,hz,hm⟩ := h.2 S hc
    exact ⟨z,hz,(subset_bound d hd l x z S hc hp hm hl).1⟩

theorem pair_at_equality {α : Type*} {n p : ℕ} (d : α → α → ℕ)
    (hd : IsMetricScoring d) (l : Fin n → α) (x : α) (hp : 2 ≤ p) (hn : p ≤ n)
    (h : ∀ i, 2*(n-1) * metricStarCost d l x ≤ n * metricStarCost d l (l i)) :
    AllMedians d l p x := by
  let f := fun j i => d (l j) (l i)
  let g := fun j i => if j = i then 0 else d x (l j) + d x (l i)
  have hb : ∀ i j, f i j ≤ g i j := by
    intro i j
    by_cases he : i = j
    · subst j
      simp [f,g,hd.1]
    · simp only [f,g,ite_eq_right he]
      rw [hd.2.1 x (l i)]
      exact hd.2.2.2 _ _ _
  have hl : (∑ j, ∑ i, g j i) ≤ ∑ j, ∑ i, f j i := by
    have hsum := sum_le_sum (s := univ) (fun i _ => h i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,← mul_sum] at hsum
    rw [show (∑ j, ∑ i, g j i) = _ from double_incidence (fun i => d x (l i))]
    exact Nat.le_of_mul_le_mul_left hsum (by omega : 0 < n)
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hne : i ≠ j := fun h => by have := congrArg Fin.val h; simp [i,j] at this
  have hge : g i j ≤ f i j := by
    by_contra! hlt
    exact not_lt.mpr hl (sum_lt_sum (fun u _ => sum_le_sum (fun v _ => hb u v))
      ⟨i,mem_univ i,sum_lt_sum (fun v _ => hb i v) ⟨j,mem_univ j,hlt⟩⟩)
  simp only [f,g,ite_eq_right hne] at hge
  refine ⟨{i,j},insert_nonempty _ _,by simpa [hne] using hp,?_⟩
  intro y
  simp [hne]
  have htr := hd.2.2.2 (l i) y (l j)
  rw [hd.2.1 (l i) y] at htr
  exact hge.trans htr

theorem all_ties_strict {α : Type*} {n p : ℕ} (d : α → α → ℕ)
    (hd : IsMetricScoring d) (l : Fin n → α) (x : α)
    (hp : 2 ≤ p) (hn : p < n) (hx : 0 < metricStarCost d l x)
    (hex : ∀ S : Finset (Fin n), S.card = p → ∃ z, MetricMedian d l S z) :
    ∃ z, AllMedians d l p z ∧ n*metricStarCost d l z < finiteBound n p*metricStarCost d l x := by
  by_cases hm : AllMedians d l p x
  · exact ⟨x,hm,Nat.mul_lt_mul_of_pos_right (by unfold finiteBound; omega) hx⟩
  unfold finiteBound
  by_cases hle : 2*(n-1) ≤ n+2*(n-p)
  · rw [min_eq_left hle]
    have h : ¬ ∀ i, 2*(n-1)*metricStarCost d l x ≤ n*metricStarCost d l (l i) :=
      fun h => hm (pair_at_equality d hd l x hp hn.le h)
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨l i,⟨{i},singleton_nonempty _,by simp; omega,by intro y; simp [hd.1]⟩,hi⟩
  · rw [min_eq_right (le_of_not_ge hle)]
    obtain ⟨S,hc,hl⟩ := light_subset hn.le (fun i => d x (l i))
    have hs : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨z,hz⟩ := hex S hc
    have h := subset_bound d hd l x z S hc (by omega) hz hl
    exact ⟨z,⟨S,hs,hc.le,hz⟩,lt_of_le_of_ne h.1 (fun he => hm ⟨S,hs,hc.le,h.2 he⟩)⟩

end

end MedianBarrier
