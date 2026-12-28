module
public import LevelTwoWern.Signature
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset
open scoped Classical

private lemma same_min {x y : Fin 8} {e : Pair8} (h : samePair (x,y) e) :
    min x.val y.val = min e.1.val e.2.val := by
  rcases e with ⟨a,b⟩
  simp only [samePair,Prod.swap_prod_mk,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact min_comm _ _

private lemma crossing_min {e d : Pair8} {f : Fin 8 → Bool} (h : CrossOnce e d f) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧
      ∀ x y : Fin 8, y ∈ template x → f x ≠ f y → min x.val y.val ∈ s := by
  have cut : ∃ m : ℕ, ∀ x y, afterDrop e d x y → f x ≠ f y → min x.val y.val = m := by
    by_cases ex : ∃ x y, afterDrop e d x y ∧ f x ≠ f y
    · obtain ⟨a,b,ha,hb⟩ := ex
      refine ⟨min a.val b.val,fun x y hx hy => ?_⟩
      rcases h x y a b hx ha hy hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact min_comm _ _
    · exact ⟨0,fun x y hx hy => False.elim (ex ⟨x,y,hx,hy⟩)⟩
  obtain ⟨m,hm⟩ := cut
  let u := min e.1.val e.2.val
  let v := min d.1.val d.2.val
  refine ⟨{u,v,m},?_,?_⟩
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
  intro x y edge cross
  simp only [mem_insert,mem_singleton]
  by_cases he : samePair (x,y) e
  · exact .inl (same_min he)
  by_cases hd : samePair (x,y) d
  · exact .inr (.inl (same_min hd))
  exact .inr (.inr (hm _ _ ⟨edge,he,hd⟩ cross))

private lemma middle_step (a c : Fin 6) (m : mates a c) (ne : a ≠ c) :
    port c ∈ template (port a) := by
  revert a c
  unfold mates
  decide +kernel

private lemma hub_step (a : Fin 6) (x : Fin 8) (h : a.val % 2 = x.val) :
    port a ∈ template x := by
  revert a x
  decide +kernel

private lemma forbidden_cross {f : Fin 8 → Bool} {s : Finset ℕ}
    (size : s.card ≤ 3) (mark : ∀ x y : Fin 8, y ∈ template x → f x ≠ f y → min x.val y.val ∈ s)
    (a b c d : Fin 6) (par : a.val % 2 ≠ b.val % 2) (ac : mates a c) (bd : mates b d)
    (ha : f (port a) = true) (hb : f (port b) = true)
    (hc : f (port c) = false) (hd : f (port d) = false) : False := by
  have sep : a ≠ d := by rintro rfl; simp [ha] at hd
  have an : a ≠ c := by rintro rfl; simp [ha] at hc
  have bn : b ≠ d := by rintro rfl; simp [hb] at hd
  have am := mark _ _ (middle_step a c ac an) (by simp [ha,hc])
  have bm := mark _ _ (middle_step b d bd bn) (by simp [hb,hd])
  unfold mates at ac bd
  have atHub (x : Fin 8) (hx : x.val ≤ 1) : x.val ∈ s := by
    have reach (i : Fin 6) (hi : i.val % 2 = x.val) (hn : f x ≠ f (port i)) : x.val ∈ s := by
      have key := mark _ _ (hub_step i x hi) hn
      rwa [min_eq_left (by change x.val ≤ i.val + 2; omega)] at key
    cases eq : f x
    · by_cases e : a.val % 2 = x.val
      · exact reach a e (by simp [eq,ha])
      · exact reach b (by omega) (by simp [eq,hb])
    · by_cases e : c.val % 2 = x.val
      · exact reach c e (by simp [eq,hc])
      · exact reach d (by omega) (by simp [eq,hd])
  let u := min (port a).val (port c).val
  let v := min (port b).val (port d).val
  have sub : ({0,1,u,v} : Finset ℕ) ⊆ s := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨atHub 0 (by decide),atHub 1 (by decide),am,bm⟩
  have exactSize : ({0,1,u,v} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    all_goals
      simp only [mem_insert,mem_singleton,u,v,port]
      omega
  exact (show ¬4 ≤ 3 by decide) (exactSize ▸ (card_le_card sub).trans size)

lemma forbidden_not_shown (o p : Options) (a b c d : Fin 6)
    (hf : forbidden a b c d) : ¬ Shows o p a b c d := by
  rintro ⟨t,u,f,ha,hb,hc,hd,h⟩
  obtain ⟨s,size,mark⟩ := crossing_min h
  rcases hf with ⟨par,⟨ac,bd⟩|⟨ad,bc⟩⟩
  · exact forbidden_cross size mark a b c d par ac bd ha hb hc hd
  · exact forbidden_cross size mark a b d c par ad bc ha hb hd hc

end LevelTwoWern
