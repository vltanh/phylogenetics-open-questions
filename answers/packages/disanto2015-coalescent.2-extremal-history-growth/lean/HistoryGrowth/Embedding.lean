import HistoryGrowth.Heaps

namespace HistoryGrowth

/-- All stem events are placed on the oldest edge. A core event with label j
is placed on spine depth k-j. Both are actual species edges of `stem t k`. -/
def heapMap (t : Tree) (root : Node t) (k : ℕ) (h : Heap t (k + 1))
    (u : Node (stem t k)) : Node (stem t k) :=
  match splitNode t k u with
  | .inl _ => spineNode t root k 0
  | .inr v => spineNode t root k ⟨k - heapLabel t h v, by omega⟩

theorem heapMap_isHistory (t : Tree) (root : Node t)
    (hroot : ∀ u, Above t root u) (k : ℕ) (h : Heap t (k + 1)) :
    IsHistory (stem t k) (heapMap t root k h) := by
  constructor
  · intro u
    cases hu : splitNode t k u with
    | inl d =>
        simpa [heapMap, hu] using spine_zero_above t root hroot k u
    | inr v =>
        have heu := eq_core_of_split t k u v hu
        rw [heapMap, hu, heu]
        exact spine_above_core t root hroot k _ v
  · intro u v huv
    have huv' := (split_above t k u v).mp huv
    cases hu : splitNode t k u with
    | inl d =>
        simpa [heapMap, hu] using
          spine_zero_above t root hroot k (heapMap t root k h v)
    | inr a =>
        cases hv : splitNode t k v with
        | inl d => simp [hu, hv, SplitAbove] at huv'
        | inr b =>
            have hab : Above t a b := by simpa [hu, hv, SplitAbove] using huv'
            have hh := heapLabel_antitone t h a b hab
            simp only [heapMap, hu, hv]
            apply (spine_above t root (hroot root) k _ _).mpr
            simp only [Fin.val_mk]
            omega

def heapToHistory (t : Tree) (root : Node t)
    (hroot : ∀ u, Above t root u) (k : ℕ) (h : Heap t (k + 1)) :
    History (stem t k) :=
  ⟨heapMap t root k h, heapMap_isHistory t root hroot k h⟩

theorem heapToHistory_injective (t : Tree) (root : Node t)
    (hroot : ∀ u, Above t root u) (k : ℕ) :
    Function.Injective (heapToHistory t root hroot k) := by
  intro h g hfg
  apply heapLabel_injective t (k + 1)
  funext u
  have hm : heapMap t root k h (coreNode t k u) =
      heapMap t root k g (coreNode t k u) :=
    congrFun (congrArg Subtype.val hfg) (coreNode t k u)
  simp only [heapMap, split_core] at hm
  have hv := congrArg Fin.val ((spine_injective t root k) hm)
  have hh := heapLabel_lt t h u
  have hg := heapLabel_lt t g u
  change k - heapLabel t h u = k - heapLabel t g u at hv
  change heapLabel t h u = heapLabel t g u
  omega

/-- This is an injection into the original ancestry-map definition, rather
than into an abstract recurrence standing in for a history count. -/
theorem heap_history_embedding (t : Tree) (k : ℕ) :
    Nonempty (Heap t (k + 1) ↪ History (stem t k)) := by
  cases t with
  | leaf =>
      refine ⟨⟨fun _ => ⟨id, ?_⟩, ?_⟩⟩
      · exact ⟨above_refl _, fun _ _ huv => huv⟩
      · intro a b _
        change PUnit at a b
        exact Subsingleton.elim a b
  | fork l r =>
      exact ⟨⟨heapToHistory (.fork l r) none (fun _ => trivial) k,
        heapToHistory_injective (.fork l r) none (fun _ => trivial) k⟩⟩

theorem heap_le_history_stem (t : Tree) (k : ℕ) :
    heapCount t (k + 1) ≤ historyCount (stem t k) := by
  obtain ⟨e⟩ := heap_history_embedding t k
  exact Fintype.card_le_of_injective e e.injective

end HistoryGrowth
