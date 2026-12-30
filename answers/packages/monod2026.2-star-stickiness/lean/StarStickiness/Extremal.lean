module

public import StarStickiness.Exchangeable

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset
open scoped BigOperators Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem point_average (f : X → ℝ) (e : X) :
    (Fintype.card X : ℝ) * (∑ p : Equiv.Perm X, f (p e)) =
      (Fintype.card (Equiv.Perm X) : ℝ) * ∑ a, f a := by
  have hsum (a : X) : (∑ p : Equiv.Perm X, f (p e)) =
      ∑ p : Equiv.Perm X, f (p a) := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a e))
    intro p
    simp
  calc
    _ = ∑ _a : X, ∑ p : Equiv.Perm X, f (p e) := by simp
    _ = ∑ a : X, ∑ p : Equiv.Perm X, f (p a) := sum_congr rfl (fun a _ => hsum a)
    _ = ∑ _p : Equiv.Perm X, ∑ a, f a := by
      rw [sum_comm]
      exact sum_congr rfl (fun p _ => Equiv.sum_comp p f)
    _ = _ := by simp

omit [Fintype X] in
theorem map_incidence (p : Equiv.Perm X) (e : LeafPair X) (x : X) :
    p x ∈ (relabelPair p e).val ↔ x ∈ e.val := by simp [relabelPair]

omit [Fintype X] in
theorem side_ne {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pairOf a b hab ≠ pairOf a c hac := by
  intro h
  have : b ∈ (pairOf a c hac).val := h ▸ (by simp [pairOf] : b ∈ (pairOf a b hab).val)
  simp [pairOf,hab.symm,hbc] at this

omit [Fintype X] in
def outlier (a : X) (s e : LeafPair X) : ℝ :=
  if a ∈ e.val then 1 else if e = s then 0 else 1/2

omit [Fintype X] in
theorem outlier_ultra (a : X) (s : LeafPair X) : Ultra (outlier a s) := by
  intro x y z hxy hxz hyz
  have hne : pairOf x y hxy ≠ pairOf y z hyz := by
    rw [pair_flip hxy]
    exact side_ne hxy.symm hyz hxz
  by_cases hx : a = x
  · exact le_max_of_le_left (by simp [outlier,hx,pairOf])
  by_cases hz : a = z
  · exact le_max_of_le_right (by simp [outlier,hz,pairOf])
  have hu : outlier a s (pairOf x z hxz) ≤ 1/2 := by
    unfold outlier
    rw [ite_eq_right (by simp [pairOf,hx,hz])]
    split_ifs <;> norm_num
  by_cases h : pairOf x y hxy = s
  · exact le_max_of_le_right (hu.trans (by
      unfold outlier
      rw [ite_eq_right (h ▸ hne.symm : pairOf y z hyz ≠ s)]
      split_ifs <;> norm_num))
  exact le_max_of_le_left (hu.trans (by unfold outlier; rw [ite_eq_right h]; split_ifs <;> norm_num))

theorem outlier_extrema {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let s := pairOf b c hbc
    let y := outlier a s
    Radius y = 1 ∧ (∀ e, e ∈ MinimumSet y ↔ e = s) ∧
      (∀ e, e ∈ MaximumSet y ↔ a ∈ e.val) := by
  intro s y
  have : Nonempty (LeafPair X) := ⟨s⟩
  have hz : y s = 0 := by simp [y,s,outlier,pairOf,hab,hac]
  have ho : y (pairOf a b hab) = 1 := by simp [y,outlier,pairOf]
  have hl : lo y = 0 := (lo_eq (e := s) (u := y) (by
    intro f; rw [hz]; unfold y outlier; split_ifs <;> norm_num)).trans hz
  have hh : hi y = 1 := (hi_eq (e := pairOf a b hab) (u := y) (by
    intro f; rw [ho]; unfold y outlier; split_ifs <;> norm_num)).trans ho
  refine ⟨by rw [radius_eq,hh,hl,sub_zero],fun e => ?_,fun e => ?_⟩
  · rw [mem_min,hl]
    refine ⟨fun he => ?_,by rintro rfl;exact hz⟩
    by_contra hne
    unfold y outlier at he
    rw [ite_eq_right hne] at he
    split_ifs at he <;> norm_num at he
  rw [mem_max,hh]
  unfold y outlier
  split_ifs <;> simp_all

theorem outlier_score {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p : Equiv.Perm X) :
    let s := pairOf b c hbc
    let y := relabel p (outlier a s)
    let v := univ.filter fun f : LeafPair X => a ∉ f.val
    RayDifference y (univ.erase s) = bit (relabelPair p s = s) ∧
      RayDifference y v = bit (p a ∈ s.val) - bit (p a = a) := by
  intro s y v
  obtain ⟨-,hm,hM⟩ := outlier_extrema hab hac hbc
  have hmin (e : LeafPair X) : e ∈ MinimumSet y ↔ relabelPair p e = s :=
    (min_relabel _ p e).trans (hm _)
  have hmax (e : LeafPair X) : e ∈ MaximumSet y ↔ a ∈ (relabelPair p e).val :=
    (max_relabel _ p e).trans (hM _)
  have hb : relabelPair p.symm (pairOf a b hab) ∈ MaximumSet y := by
    rw [hmax,show relabelPair p (relabelPair p.symm _) = _ from undo_pair p.symm _]
    simp [pairOf]
  have hc : relabelPair p.symm (pairOf a c hac) ∈ MaximumSet y := by
    rw [hmax,show relabelPair p (relabelPair p.symm _) = _ from undo_pair p.symm _]
    simp [pairOf]
  have he : (MaximumSet y ∩ univ.erase s).Nonempty := by
    by_cases he : relabelPair p.symm (pairOf a b hab) = s
    · have hn : relabelPair p.symm (pairOf a c hac) ≠ s := by
        rw [← he]
        exact (pairPerm p.symm).injective.ne (side_ne hab hac hbc).symm
      exact ⟨_,mem_inter.mpr ⟨hc,mem_erase.mpr ⟨hn,mem_univ _⟩⟩⟩
    exact ⟨_,mem_inter.mpr ⟨hb,mem_erase.mpr ⟨he,mem_univ _⟩⟩⟩
  have hf : MinimumSet y ⊆ univ.erase s ↔ relabelPair p s ≠ s := by
    refine ⟨fun h h' => (mem_erase.mp (h ((hmin s).mpr h'))).1 rfl,fun h e he => ?_⟩
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact h ((hmin _).mp he)
  have hx : (MaximumSet y ∩ v).Nonempty ↔ p a ≠ a := by
    constructor
    · rintro ⟨e,he⟩ heq
      obtain ⟨hl,hr⟩ := mem_inter.mp he
      exact (mem_filter.mp hr).2 ((map_incidence p e a).mp (heq.symm ▸ (hmax e).mp hl))
    intro h
    have hm' (e : LeafPair X) : relabelPair p.symm e ∈ v ↔ p a ∉ e.val := by
      simp only [v,mem_filter,mem_univ,true_and,← map_incidence p _ a,
        show ∀ e, relabelPair p (relabelPair p.symm e) = e from undo_pair p.symm]
    by_cases he : p a = b
    · exact ⟨_,mem_inter.mpr ⟨hc,(hm' _).mpr (by simp [pairOf,he,hab.symm,hbc])⟩⟩
    exact ⟨_,mem_inter.mpr ⟨hb,(hm' _).mpr (by simp [pairOf,h,he])⟩⟩
  have hg : MinimumSet y ⊆ v ↔ p a ∉ s.val := by
    constructor
    · intro h he
      have hs : relabelPair p.symm s ∈ MinimumSet y := (hmin _).mpr (undo_pair p.symm s)
      exact (mem_filter.mp (h hs)).2 ((map_incidence p _ a).mp (by
        rw [show relabelPair p (relabelPair p.symm s) = s from undo_pair p.symm s]
        exact he))
    exact fun h e he => mem_filter.mpr ⟨mem_univ _,fun hh =>
      h (((hmin e).mp he) ▸ (map_incidence p e a).mpr hh)⟩
  unfold RayDifference
  rw [if_congr hf rfl rfl,if_congr hx rfl rfl,if_congr hg rfl rfl,ite_eq_left he]
  simp only [bit_eq]
  split_ifs <;> simp_all

theorem Proofs.extremal_orbit {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (y : LeafPair X → ℝ) (w v : Finset (LeafPair X)),
      Ultra y ∧ Radius y = 1 ∧ w.Nonempty ∧ w ≠ univ ∧ v.Nonempty ∧ v ≠ univ ∧ PartitionSet v ∧
      ((Fintype.card X).choose 2 : ℝ) * SampleSlope (fun _ => 1) (fun p => relabel p y) w =
        (Fintype.card (Equiv.Perm X) : ℝ) ∧
      (Fintype.card X : ℝ) * SampleSlope (fun _ => 1) (fun p => relabel p y) v =
        (Fintype.card (Equiv.Perm X) : ℝ) := by
  let s := pairOf b c hbc
  let y := outlier a s
  let v := univ.filter fun f : LeafPair X => a ∉ f.val
  have hr : Radius y = 1 := (outlier_extrema hab hac hbc).1
  have hs : pairOf a b hab ≠ s := by
    rw [pair_flip hab]
    exact side_ne hab.symm hbc hac
  refine ⟨y,univ.erase s,v,outlier_ultra _ _,hr,
    ⟨_,mem_erase.mpr ⟨hs,mem_univ _⟩⟩,fun h => (mem_erase.mp (h.symm ▸ mem_univ s)).1 rfl,
    ⟨s,by simp [v,s,pairOf,hab,hac]⟩,fun h => ?_,partition_iff.mpr ?_,?_,?_⟩
  · have : pairOf a b hab ∈ v := h.symm ▸ mem_univ _
    simp [v,pairOf] at this
  · intro i j k hij hik hjk h₁ h₂
    simp only [v,mem_filter,mem_univ,true_and,pairOf,mem_insert,mem_singleton] at h₁ h₂ ⊢
    exact fun h => h.elim (fun h => h₁ (.inl h)) (fun h => h₂ (.inr h))
  · have h := pair_average (fun e => bit (e = s)) s
    simp only [bit_eq,sum_boole,filter_eq',mem_univ,ite_true,card_singleton,Nat.cast_one,mul_one] at h
    rw [pair_count] at h
    have hw (p : Equiv.Perm X) : RayDifference (relabel p y) (univ.erase s) =
        bit (relabelPair p s = s) := (outlier_score hab hac hbc p).1
    simpa only [SampleSlope,radius_relabel,hr,hw,bit_eq,one_mul,sum_boole] using h
  have hv (p : Equiv.Perm X) : RayDifference (relabel p y) v =
      bit (p a ∈ s.val) - bit (p a = a) := (outlier_score hab hac hbc p).2
  simp only [SampleSlope,radius_relabel,hr,hv,one_mul,sum_sub_distrib,mul_sub]
  rw [point_average (fun x => bit (x ∈ s.val)) a,point_average (fun x => bit (x = a)) a]
  rw [count_inter,inter_univ,s.property]
  simp [bit_eq]
  ring


end StarStickinessDraft
