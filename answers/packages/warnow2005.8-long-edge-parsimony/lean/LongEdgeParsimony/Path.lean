module

public import LongEdgeParsimony.Prune
public import LongEdgeParsimony.Component

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}



open Decomposition Relation

theorem links_mono {E F : Net b} (h : E ⊆ F) {x y : Bits b}
    (hw : ReflTransGen (Link E) x y) : ReflTransGen (Link F) x y := by
  exact ReflTransGen.mono (fun _ _ hm => hm.imp (fun hz => h hz) (fun hz => h hz)) x y hw

theorem cost_union (w : Fin b → ℕ) (E F : Net b) :
    cost w (E ∪ F) ≤ cost w E + cost w F := by
  unfold cost
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

/-- An eligible path of weighted length at most the Hamming distance. -/
theorem eligible_path {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b)
    (hDistinct : ∀ i j, i ≠ j →
      (∃ v ∈ Leaves T, D v i ≠ D v j) ∧ (∃ v ∈ Leaves T, D v i = D v j))
    (w : Fin b → ℕ) (x t : Bits b)
    (hx : Eligible D T Finset.univ x) (ht : Eligible D T Finset.univ t) :
    ∃ E : Finset (Bits b × Bits b),
      (∀ e ∈ E, CubeEdge Finset.univ e.1 e.2 ∧ Eligible D T Finset.univ e.1 ∧
        Eligible D T Finset.univ e.2) ∧
      Relation.ReflTransGen (fun a c => (a,c) ∈ E ∨ (c,a) ∈ E) x t ∧
      (∑ e ∈ E, CubeLength w e.1 e.2) ≤ CubeLength w x t := by
  classical
  let diff (y : Bits b) := univ.filter fun i => y i ≠ t i
  generalize he : diff x = s
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    subst s
    by_cases hn : (diff x).Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image (diff x)
        (fun i => (Side D T i (x i)).card) hn
      obtain ⟨hiK,hne⟩ := mem_filter.mp hi
      let z := Function.update x i (t i)
      have zi : z i = t i := by simp [z]
      have zj (j) (h : j ≠ i) : z j = x j := Function.update_of_ne h _ _
      have ok (j) (hj : j ∈ univ) : PatternsOn D T i j (z i) (z j) := by
        by_cases eq : j = i
        · subst j; rw [zi]; exact ht i hiK i hiK
        rw [zi,zj _ eq]
        by_contra bad
        have hdiff : j ∈ diff x :=
          mem_filter.mpr ⟨hj,fun e => bad (e.symm ▸ ht i hiK j hj)⟩
        have sub : Side D T j (x j) ⊆ Side D T i (x i) := by
          intro u hu
          obtain ⟨m,e⟩ := mem_filter.mp hu
          have ht' : D u i ≠ t i := fun a => bad ⟨u,m,a,e⟩
          exact mem_filter.mpr ⟨m,same_bool ht' hne⟩
        exact (not_lt.mpr (hmin j hdiff))
          (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,side_ne hDistinct eq _ _⟩))
      have hz : Eligible D T univ z := by
        intro j hj k hk
        by_cases a : j = i
        · subst j; exact ok k hk
        by_cases c : k = i
        · subst k; exact mirror (ok j hj)
        rw [zj _ a,zj _ c]
        exact hx j hj k hk
      have step : CubeEdge univ x z :=
        ⟨i,hiK,by rwa [zi],fun j h => (zj j h).symm⟩
      have d : diff z = (diff x).erase i := by
        ext j
        by_cases e : j = i
        · subst j; simp [diff,zi]
        simp [diff,zj j e,e]
      obtain ⟨E,good,path,bound⟩ := ih _ (erase_ssubset hi) z hz d
      refine ⟨{(x,z)} ∪ E, ?_, ?_, ?_⟩
      · intro e he
        rcases mem_union.mp he with h | h
        · rw [mem_singleton.mp h]; exact ⟨step,hx,hz⟩
        exact good e h
      · exact ReflTransGen.head (Or.inl (by simp)) (links_mono subset_union_right path)
      · apply le_trans (cost_union w _ _)
        apply le_trans (Nat.add_le_add_left bound _)
        simp only [cost,sum_singleton,CubeLength,← sum_add_distrib]
        apply sum_le_sum
        intro j _
        by_cases e : j = i
        · subst j; simp [zi]
        simp [zj j e]
    have eq : x = t := by
      funext i
      by_contra h
      exact hn ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    subst x
    exact ⟨∅,by simp,.refl,by simp⟩

end LongEdgeParsimonyProof
