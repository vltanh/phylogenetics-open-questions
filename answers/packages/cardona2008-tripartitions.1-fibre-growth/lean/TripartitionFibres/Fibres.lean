module

public import TripartitionFibres.Colours
public import TripartitionFibres.Fixed
public import TripartitionFibres.Multisets

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

open Spine

variable {k : ℕ}

theorem completion_fibre {k : ℕ} (hk : 0 < k)
    (p : Equiv.Perm (Option (Fin k))) :
    ((completion p).support =
        (completion (Equiv.refl (Option (Fin k)))).support ↔ p none = none) ∧
    ((completion p).multiplicity =
        (completion (Equiv.refl (Option (Fin k)))).multiplicity ↔ p none = none) := by
  let r := Equiv.refl (Option (Fin k))
  have hr : Anchored (route r) := ⟨(route_bij r).2,by simp [r,route]⟩
  have hs : (completion p).support = (completion r).support → p none = none := by
    intro he
    rw [(complete_iso hk p).sup,(complete_iso hk r).sup] at he
    simpa [route] using marked_forces (route_bij p) hr he
  have hm : p none = none → (completion p).multiplicity = (completion r).multiplicity := by
    intro he
    rw [(complete_iso hk p).mult,(complete_iso hk r).mult]
    apply mass_eq ⟨(route_bij p).2,by simp [route,he]⟩ hr
    funext j
    rw [many_one _ (route_bij p),many_one _ (route_bij r)]
  have hw : (completion p).multiplicity = (completion r).multiplicity →
      (completion p).support = (completion r).support := by
    intro he
    unfold Network.support
    rw [he]
  exact ⟨⟨hs,hw ∘ hm⟩,⟨hs ∘ hw,hm⟩⟩

theorem factorial_common_multiset (k : ℕ) (hk : 0 < k) :
    ∃ G : Fin k.factorial → Network (k + 2),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  let e := (Fintype.equivFinOfCardEq
    (show Fintype.card (Equiv.Perm (Fin k)) = k.factorial by simp [Fintype.card_perm])).symm
  let π := fun i => Equiv.optionCongr (e i)
  have hf (i) := (completion_fibre hk (π i)).2.mpr (show π i none = none from rfl)
  exact ⟨fun i => completion (π i),fun i => ((completions_distinct hk).1 _).1,
    fun i j => (hf i).trans (hf j).symm, fun i j hne he =>
      hne (e.injective (Equiv.optionCongr_injective ((completions_distinct hk).2 _ _ |>.mp he)))⟩

theorem exact_multiset {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {m : ℕ | ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)} (n-2).factorial := by
  refine ⟨?_,?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · let f := finSuccEquiv 0
      refine ⟨fun _ => full f,fun _ => binary f f.bijective,fun _ _ => rfl,?_⟩
      intro i j hn
      have : i = j := Subsingleton.elim (α := Fin 1) i j
      exact (hn this).elim
    exact factorial_common_multiset k hk
  · rintro m ⟨G,h,c,d⟩
    exact common_multiset_upper_bound (by omega) G h c d

end TripartitionFibresChallenge
