module
public import CavenderQuartet.Sign
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CavenderQuartet
open Finset
open scoped Classical

set_option maxHeartbeats 5200000

def mix (a b : ℝ) : ℝ := a * (1-b) + b * (1-a)

def base (a b m : ℝ) : ℝ := a*b + (1-a)*(1-b)*m^2

def joint (m t : ℝ) (u : Bool × Bool) :=
  (1 + m * sign u.1) / 2 * redraw m t u.1 u.2

def pair (a b m : ℝ) (x : Bool) :=
  (a * sign x + (1-a)*m)*(b * sign x + (1-b)*m)

lemma joint_swap (m t : ℝ) (u : Bool × Bool) : joint m t u.swap = joint m t u := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> simp [joint,redraw,sign] <;> ring

lemma pair_bound {a b c d m t : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (hm : m ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ u, joint m t u * (pair a b m u.1 * pair c d m u.2)) ≤
      ∑ u, joint m t u * pair a b m u.1 := by
  have aux : 0 ≤ 1 - m^2 := by nlinarith [hm.1,hm.2]
  have h : 0 ≤ (1-m^2)*((1-c)*(1-d)*(base a b m + mix a b*m^2) +
      mix c d*(base a b m + mix a b*m^2*(1-t))) := by
    simp only [Set.mem_Icc] at ha hb hc hd ht
    obtain ⟨a0,a1⟩ := ha
    obtain ⟨b0,b1⟩ := hb
    obtain ⟨c0,c1⟩ := hc
    obtain ⟨d0,d1⟩ := hd
    have e := sub_nonneg.mpr a1
    have f := sub_nonneg.mpr b1
    have g := sub_nonneg.mpr c1
    have i := sub_nonneg.mpr d1
    have j := sub_nonneg.mpr ht.2
    unfold mix base
    positivity
  apply sub_nonneg.mp
  convert h using 1
  norm_num [Fintype.sum_prod_type,joint,pair,redraw,sign,mix,base]
  ring

lemma pair_both {a b c d m t : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (hm : m ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ u, joint m t u * (pair a b m u.1 * pair c d m u.2)) ≤
      (∑ u, joint m t u * pair a b m u.1) ∧
    (∑ u, joint m t u * (pair a b m u.1 * pair c d m u.2)) ≤
      ∑ u, joint m t u * pair c d m u.2 := by
  refine ⟨pair_bound ha hb hc hd hm ht,?_⟩
  rw [← Equiv.sum_comp (Equiv.prodComm Bool Bool) (fun u => joint m t u * (pair a b m u.1 * pair c d m u.2)),
      ← Equiv.sum_comp (Equiv.prodComm Bool Bool) (fun u => joint m t u * pair c d m u.2)]
  simp only [Equiv.prodComm_apply,joint_swap,Prod.fst_swap,Prod.snd_swap,
    mul_comm (pair a b m _)]
  exact pair_bound hc hd ha hb hm ht

theorem stationary_bounds (s : Split) (p : Fin 4 → ℝ) (m t : ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hm : m ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    respectsSplit s (moments (stationary s m p t)) := by
  have he (k : Fin 7) : moments (stationary s m p t) k =
      ∑ u, joint m t u * ∏ i : Fin 4, if i ∈ select k then
        p i * sign (if side s i then u.1 else u.2) + (1-p i)*m else 1 := by
    exact conditional (joint m t) (fun u i => p i *
      sign (if side s i then u.1 else u.2) + (1-p i)*m) k
  cases s
  · have h := pair_both (hp 0) (hp 1) (hp 2) (hp 3) hm ht
    norm_num [respectsSplit,he,splitIndices,Fin.prod_univ_four,side,select]
    simpa only [pair, mul_assoc] using h
  · have h := pair_both (hp 0) (hp 2) (hp 1) (hp 3) hm ht
    norm_num [respectsSplit,he,splitIndices,Fin.prod_univ_four,side,select]
    simpa only [pair,mul_assoc,mul_left_comm,mul_comm] using h
  · have h := pair_both (hp 0) (hp 3) (hp 1) (hp 2) hm ht
    norm_num [respectsSplit,he,splitIndices,Fin.prod_univ_four,side,select]
    simpa only [pair,mul_assoc,mul_left_comm,mul_comm] using h

theorem tree_cherry_bounds (s : Split) (p : Fin 4 → ℝ) (t : ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    respectsSplit s (moments (treeLaw s p t)) := by
  have eq : treeLaw s p t = stationary s 0 p t := by
    funext x
    simp [stationary,treeLaw,redraw,kernel]
  rw [eq]
  exact stationary_bounds s p 0 t hp (by norm_num) ht

end CavenderQuartet
