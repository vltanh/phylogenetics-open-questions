module

public import ThreeBlob.Cuts

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

theorem Fork.singleton (h : N.Fork v i j) (ht : ¬ N.Under t v (N.tip i)) :
    ∃ s, N.Under s v (N.tip j) ∧ ¬N.Under s v (N.tip i) := by
  obtain ⟨s,hs,_⟩ := N.chosen_descendants v t
  let z := fun x => if N.Reach v x ∧ x ≠ v ∧ N.Reach x (N.tip j) then s x else t x
  refine ⟨z,inherited_path (hs _ h.right) ?_,?_⟩
  · intro x hx hx' hn
    exact ite_eq_left ⟨hx,hn,hx'⟩
  intro hi
  refine ht (inherited_path hi ?_)
  intro x hx hx' hn
  have hm : ¬ (N.Reach v x ∧ x ≠ v ∧ N.Reach x (N.tip j)) :=
    fun h₀ => h.ne (h.single hx hn hx' h₀.2.2)
  exact (ite_eq_right hm).symm

theorem TreeArc.picked {e : E} (he : N.TreeArc e) (s : V → Bool) :
    N.pick (N.head e) (s (N.head e)) = e := he _ (N.enters _ (N.source e) _)

theorem TreeArc.used {e : E} (he : N.TreeArc e) (s : V → Bool) (x : V) :
    N.hits s e x ↔ N.Under s (N.head e) x :=
  and_iff_right (he.picked s)

theorem Fork.change (h : N.Fork v i j) (ht : ¬ N.Under t v (N.tip i))
    {e : E} (he : N.head e = v) (hte : N.TreeArc e) :
    ∃ k, N.Moves e k j := by
  obtain ⟨k,hki,hkj⟩ := third_port h.ne
  have hk (s : V → Bool) : ¬N.Under s v (N.tip k) :=
    fun h₀ => (h.pair_only (forget h₀)).elim hki hkj
  obtain ⟨s,hs,_⟩ := N.chosen_descendants v t
  obtain ⟨u,huj,hui⟩ := h.singleton ht
  refine ⟨k,hkj,⟨s,?_⟩,u,?_⟩
  · intro d hd
    rw [hte.used,hte.used,he]
    rcases ports h.ne hki hkj d with rfl | rfl | h₀
    · exact fun h₀ => hk s (h₀.mpr (hs _ h.left))
    · exact fun h₀ => hk s (h₀.mpr (hs _ h.right))
    exact (hd h₀).elim
  intro d hd
  rw [hte.used,hte.used,he]
  intro hd'
  have hu := hd'.mp huj
  rcases ports h.ne hki hkj d with rfl | h₀ | rfl
  · exact hui hu
  · exact hd h₀
  exact hk u hu

/-- `thm:move` A nontrivial central blob forces a tree arc to change arms. -/
theorem move_of_not_star [Fintype V] (hn : ¬ N.Star) :
    ∃ e i j, N.TreeArc e ∧ N.Moves e i j := by
  obtain ⟨v,i,j,h⟩ := N.fork_exists
  have hc : ¬ N.Closed v := fun h₀ => hn ⟨v,i,j,h,h₀⟩
  have hb := mt closed_of_dominates hc
  push Not at hb
  obtain ⟨a,ha,s,hs⟩ := hb
  obtain ⟨e,he,hte⟩ := h.stable_arc
  rcases h.pair_only ha with rfl | rfl
  · obtain ⟨k,hk⟩ := h.change hs he hte
    exact ⟨e,k,j,hte,hk⟩
  obtain ⟨k,hk⟩ := h.symm.change hs he hte
  exact ⟨e,k,i,hte,hk⟩

/-- `thm:move` In a fixed switching an arc cannot lie on distinct arms. -/
theorem arm_disjoint {e : E} (hne : i ≠ j) (hi : N.arm s i e) : ¬ N.arm s j e := by
  obtain ⟨k,hki,hkj⟩ := third_port hne
  intro hj
  exact hi j hne.symm (by have h₁ := hi k hki; have h₂ := hj k hkj; tauto)

/-- `lem:arms` Switched path distances are the sums of the end arms. -/
theorem distance_eq [Fintype E] (N : Network V E) (l : E → ℝ) (s : V → Bool)
    (hne : i ≠ j) :
    N.Distance l s i j = N.Length l s i + N.Length l s j := by
  obtain ⟨k,hki,hkj⟩ := third_port hne
  simp only [Distance,Length,ArmEdges,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have h (a b c : Port) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
      N.arm s a e ↔ ¬ (N.hits s e (N.tip a) ↔ N.hits s e (N.tip b)) ∧
        ¬ (N.hits s e (N.tip a) ↔ N.hits s e (N.tip c)) := by
    refine ⟨fun h => ⟨h _ hab.symm,h _ hca⟩,?_⟩
    rintro ⟨h₁,h₂⟩ d hd
    rcases ports hab hca hcb d with rfl | rfl | rfl
    · exact (hd rfl).elim
    · exact h₁
    exact h₂
  rw [h i j k hne hki hkj,h j i k hne.symm hkj hki]
  by_cases ha : N.hits s e (N.tip i) <;> by_cases hb : N.hits s e (N.tip j) <;>
    by_cases hc : N.hits s e (N.tip k) <;> simp [ha,hb,hc]

/-- `lem:arms` The distance triple recovers all arm lengths. -/
theorem distance_recovery [Fintype E] (N : Network V E) (l : E → ℝ) (s : V → Bool) :
    tripodArms (N.Distance l s 0 1) (N.Distance l s 0 2) (N.Distance l s 1 2) =
      (N.Length l s 0, N.Length l s 1, N.Length l s 2) := by
  rw [distance_eq _ _ _ (by decide : (0 : Port) ≠ 1),
      distance_eq _ _ _ (by decide : (0 : Port) ≠ 2),
      distance_eq _ _ _ (by decide : (1 : Port) ≠ 2)]
  ext <;> simp [tripodArms] <;> ring

end Network

end ThreeBlob
