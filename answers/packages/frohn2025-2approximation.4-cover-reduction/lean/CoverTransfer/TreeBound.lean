module

public import CoverTransfer.RoundDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

private theorem avg_ge_min {S : Type} [Fintype S] (p u : S → ℝ)
    (hp : distribution p) (a : S) (ha : ∀ i, u a ≤ u i) : u a ≤ avg p u := by
  calc
    u a = (∑ i, p i) * u a := by simp [hp.2]
    _ ≤ avg p u := by
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hp.1 i)

private theorem oscillation {S : Type} [Fintype S] (p q m : S → ℝ)
    (hp : distribution p) (hq : distribution q) (a : ℝ)
    (lo : ∀ i, a ≤ m i) (hi : ∀ i, m i ≤ a + 1) :
    avg p m ≤ avg q m + tv p q := by
  have h (i : S) : p i * m i - q i * m i - (p i - q i) * a ≤ max (p i - q i) 0 := by
    rw [show p i * m i - q i * m i - (p i - q i) * a = (p i - q i) * (m i - a) by ring]
    rcases le_total (p i) (q i) with le|ge
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
        (sub_nonneg.mpr (lo i))).trans (le_max_right _ _)
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ge) (by linarith [hi i])).trans
      (le_max_left _ _)
  have t := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,sum_sub_distrib,hp.2,hq.2] at t
  unfold avg tv
  linarith

theorem leafMessage {S : Type} [Fintype S] [Nonempty S] (p q u : S → ℝ)
    (hp : distribution p) (hq : distribution q) :
    ∃ m : S → ℝ, (∀ s, IsLeast {r | ∃ t, u t + change s t = r} (m s)) ∧
      avg p m ≤ avg q u + tv p q := by
  choose best _ low using fun s => exists_min_image univ (fun t => u t + change s t)
    univ_nonempty
  let m (s : S) := u (best s) + change s (best s)
  obtain ⟨a,_,ha⟩ := exists_min_image univ u univ_nonempty
  have ub (s : S) : m s ≤ u s := by
    simpa [m,change] using low s s (mem_univ _)
  have lo (s : S) : u a ≤ m s := by
    unfold m change
    split <;> linarith [ha (best s) (mem_univ _)]
  have hi (s : S) : m s ≤ u a + 1 := by
    refine (low s a (mem_univ _)).trans ?_
    unfold change
    split <;> linarith
  refine ⟨m,fun s => ⟨⟨best s,rfl⟩,?_⟩,
    (oscillation p q m hp hq (u a) lo hi).trans (add_le_add_left ?_ _)⟩
  · rintro _ ⟨t,rfl⟩
    exact low s t (mem_univ _)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ub i) (hq.1 i)

private theorem totalAbsorb {V E S : Type} [Fintype V] [Fintype S] (F : Forest V E)
    (A : Finset E) (e : E) (he : e ∈ A) (u p : V → S → ℝ) (m : S → ℝ)
    (ok : avg (p (F.src e)) m ≤ avg (p (F.dst e)) (u (F.dst e)) +
      tv (p (F.src e)) (p (F.dst e))) :
    treeLP F (A.erase e) (absorb u (F.src e) (F.dst e) m) p ≤ treeLP F A u p := by
  have t (v : V) :
      avg (p v) (absorb u (F.src e) (F.dst e) m v) =
        avg (p v) (u v) + (if v = F.src e then avg (p v) m else 0) -
        if v = F.dst e then avg (p v) (u (F.dst e)) else 0 := by
    simp only [avg,absorb,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      mul_ite,mul_zero,sum_ite_irrel,sum_const_zero]
  unfold treeLP
  simp only [t,sum_sub_distrib,sum_add_distrib,Fintype.sum_ite_eq']
  rw [← sum_erase_add A (fun i => tv (p (F.src i)) (p (F.dst i))) he]
  linarith

private theorem restoreLeaf {V E S : Type} [Fintype V] (F : Forest V E)
    (A : Finset E) (e : E) (he : e ∈ A)
    (terminalArc : ∀ i ∈ A, F.rank (F.dst i) ≤ F.rank (F.dst e))
    (u : V → S → ℝ) (m : S → ℝ)
    (exactCost : ∀ s, IsLeast {r | ∃ t, u (F.dst e) t + change s t = r} (m s))
    (x : V → S) :
    ∃ y, treeCost F A u y =
      treeCost F (A.erase e) (absorb u (F.src e) (F.dst e) m) x := by
  obtain ⟨s,ok⟩ := (exactCost (x (F.src e))).1
  let y := Function.update x (F.dst e) s
  have src (i : E) (hi : i ∈ A) : y (F.src i) = x (F.src i) :=
    Function.update_of_ne (fun h => (lt_of_lt_of_le (F.forward i)
      (terminalArc i hi)).ne (congrArg F.rank h)) _ _
  have dst (i : E) (hi : i ∈ A.erase e) : y (F.dst i) = x (F.dst i) :=
    Function.update_of_ne (fun h => (mem_erase.mp hi).1 (F.unique h)) _ _
  have a : (∑ i ∈ A.erase e, change (y (F.src i)) (y (F.dst i))) =
      ∑ i ∈ A.erase e, change (x (F.src i)) (x (F.dst i)) := by
    apply sum_congr rfl
    intro i hi
    rw [src i (mem_erase.mp hi).2,dst i hi]
  have v (j : V) : u j (y j) = u j (x j) +
      (if j = F.dst e then u j s else 0) - if j = F.dst e then u j (x j) else 0 := by
    by_cases eq : j = F.dst e
    · subst j
      simp [y]
    simp [y,eq]
  refine ⟨y,?_⟩
  unfold treeCost
  rw [← sum_erase_add A (fun i => change (y (F.src i)) (y (F.dst i))) he,a,src e he,
    show y (F.dst e) = s from Function.update_self _ _ _]
  simp only [v,absorb,sum_sub_distrib,sum_add_distrib,Fintype.sum_ite_eq']
  linarith

theorem forestLabelling {V E S : Type} [Fintype V] [Fintype S] [Nonempty S]
    (F : Forest V E) (A : Finset E) (u p : V → S → ℝ) (law : ∀ v, distribution (p v)) :
    ∃ x, treeCost F A u x ≤ treeLP F A u p := by
  induction A using Finset.strongInductionOn generalizing u with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨e,he,last⟩ := exists_max_image A (fun i => F.rank (F.dst i)) h
      obtain ⟨m,eq,a⟩ := leafMessage _ _ (u (F.dst e)) (law (F.src e)) (law (F.dst e))
      obtain ⟨x,hx⟩ := ih (A.erase e) (erase_ssubset he)
        (absorb u (F.src e) (F.dst e) m)
      obtain ⟨y,hy⟩ := restoreLeaf F A e he last u m eq x
      exact ⟨y,hy.le.trans (hx.trans (totalAbsorb F A e he u p m a))⟩
    have hn := not_nonempty_iff_eq_empty.mp h
    choose x _ best using fun v => exists_min_image (univ : Finset S) (u v) univ_nonempty
    refine ⟨x,?_⟩
    simp only [treeCost,treeLP,hn,sum_empty,add_zero]
    exact sum_le_sum fun v _ => avg_ge_min _ _ (law v) (x v) (fun i => best v i (mem_univ _))

end
end CoverTransfer
