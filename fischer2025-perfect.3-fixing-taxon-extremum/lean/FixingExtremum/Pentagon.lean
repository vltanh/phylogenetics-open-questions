module

public import FixingExtremum.Sharp
public import FixingExtremum.Cone

@[expose] public section

namespace FixingExtremum.Sharp

/-- The five complements of adjacent pairs on the five-cycle. -/
def pentagon : Finset (Finset (Fin 5)) :=
  {{2,3,4}, {0,3,4}, {0,1,4}, {0,1,2}, {1,2,3}}

theorem pentagon_uniform : Uniform 3 Finset.univ pentagon := by
  unfold Uniform
  decide +kernel

theorem pentagon_stable : Stable Finset.univ pentagon := by
  unfold Stable
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pentagon_colors : Colors 3 Finset.univ pentagon := by
  unfold Colors
  decide +kernel

def seed3 : Example 3 (Finset.univ : Finset (Fin 5)) 5 where
  missing := pentagon
  mark := 0
  mark_mem := by simp
  uniform := pentagon_uniform
  stable := pentagon_stable
  colors := pentagon_colors
  card_eq := by decide +kernel
  degree := by decide +kernel

/-- Grow a 3-uniform example on n−(k−3) labelled vertices into the full
k-uniform one by adding each unused vertex to all its missing members. -/
theorem coned_three_example {α : Type*} [DecidableEq α] {k : Nat}
    (U : Finset α) (hk : 3 ≤ k) (hn : k+2 ≤ U.card)
    {A : Finset α} (au : A ⊆ U) (hA : A.card = U.card - (k-3))
    (E : Example 3 A (5 + 3 * (U.card - (k - 3) - 5))) :
    ∃ D : Finset (Finset α), Uniform k U D ∧ Stable U D ∧
      NoCut k U D ∧ D.Nonempty ∧ D.card = 3*(U.card-k)-1 := by
  let N : Finset α := U \ A
  have apart : Disjoint N A := Finset.sdiff_disjoint
  have cover : A ∪ N = U := by ext x; simp [N]; grind
  have ncard : N.card = k-3 := by
    rw [show N = _ from rfl,Finset.card_sdiff_of_subset au, hA]
    omega
  have nonempty : E.missing.Nonempty := Finset.card_pos.mp (by rw [E.card_eq]; omega)
  obtain ⟨D,uniform,st,cut,ne,card⟩ := cone_iterate E.uniform E.stable
    (noCut_of_colors (by decide) E.colors) nonempty N apart
  rw [cover] at uniform st cut
  have num : 3+N.card = k := by omega
  rw [num] at uniform cut
  refine ⟨D,uniform,st,cut,ne,?_⟩
  rw [card,E.card_eq]
  omega

/-- Every specified taxon set at a feasible order admits a sharp example. -/
theorem all_taxon_sets_attain {α : Type*} [DecidableEq α] {k : Nat} (U : Finset α)
    (hk : 3 ≤ k) (hn : k+2 ≤ U.card) :
    ∃ D : Finset (Finset α), Uniform k U D ∧ Stable U D ∧ NoCut k U D ∧
      D.Nonempty ∧ D.card = 3*(U.card-k)-1 := by
  classical
  let m := U.card - (k-3)
  have hm : 5 ≤ m := by dsimp [m]; omega
  obtain ⟨e⟩ := extend_to_order seed3 hm
  let toU : Fin m ↪ ↥U := (Fin.castLEEmb (Nat.sub_le ..)).trans U.equivFin.symm.toEmbedding
  let lab : Fin m ↪ α := toU.trans (Function.Embedding.subtype _)
  have sub : Finset.univ.map lab ⊆ U := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact (toU i).property
  exact coned_three_example U hk hn sub (by simp [m]) (e.map lab)

/-- The form on the standard n-element type. -/
theorem all_orders_attain {k n : Nat} (hk : 3 ≤ k) (hn : k+2 ≤ n) :
    ∃ D : Finset (Finset (Fin n)), Uniform k Finset.univ D ∧ Stable Finset.univ D ∧
      NoCut k Finset.univ D ∧ D.Nonempty ∧ D.card = 3*(n-k)-1 := by
  simpa using all_taxon_sets_attain (Finset.univ : Finset (Fin n)) hk (by simpa using hn)

end FixingExtremum.Sharp
