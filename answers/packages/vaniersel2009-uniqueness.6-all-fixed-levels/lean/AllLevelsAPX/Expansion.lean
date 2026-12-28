module

public import AllLevelsAPX.Insert

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {k n : ℕ} {r f : ℕ → ℕ}

theorem removable
    (notInj : ¬ Set.InjOn f (↑(range (n+1)) : Set ℕ)) (r : ℕ → ℕ) :
    ∃ d < n+1, (∃ j < n+1, j ≠ d ∧ f j = f d) ∧
      ∀ i < n+1, f i = f d → r d ≤ r i := by
  unfold Set.InjOn at notInj
  push Not at notInj
  obtain ⟨a,ha,b,hb,eq,ne⟩ := notInj
  let X := (range (n+1)).filter fun i => f i = f a
  obtain ⟨d,hd,best⟩ := X.exists_min_image r ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨inRange,fa⟩ := mem_filter.mp hd
  refine ⟨d,mem_range.mp inRange,?_,fun i hi fi =>
    best _ (mem_filter.mpr ⟨mem_range.mpr hi,fi.trans fa⟩)⟩
  by_cases same : d = a
  · exact ⟨b,mem_range.mp hb,same ▸ ne.symm,eq.symm.trans fa.symm⟩
  · exact ⟨a,mem_range.mp ha,Ne.symm same,fa.symm⟩

theorem stage_exists (hk : 1 ≤ k) (shape : FrameShape k) (n : ℕ)
    (f r : ℕ → ℕ) (assign : Assignment k n f) :
    ∃ N, Nonempty (Stage k n f r N) := by
  induction n generalizing f r with
  | zero =>
    obtain ⟨i,h,_⟩ := assign.2 _ (slots hk).1
    omega
  | succ n ih =>
    by_cases inj : Set.InjOn f (↑(range (n+1)) : Set ℕ)
    · exact basic_stage hk shape assign inj r
    obtain ⟨d,hd,⟨j,hj,ne,same⟩,low⟩ := removable inj r
    let σ := Equiv.swap d n
    have inv (i : ℕ) : σ (σ i) = i := Equiv.swap_apply_self _ _ _
    have into (i : ℕ) (h : i < n+1) : σ i < n+1 := by
      simp only [σ,Equiv.swap_apply_def]
      split_ifs <;> omega
    have upto (i : ℕ) (h : i < n+1) (ne : i ≠ d) : σ i < n := by
      have no : σ i ≠ n := fun eq => ne (σ.injective (eq.trans (Equiv.swap_apply_left _ _).symm))
      have := into i h
      omega
    let g := f ∘ σ
    let s := r ∘ σ
    have gn : g n = f d := congrArg f (Equiv.swap_apply_right _ _)
    have sn : s n = r d := congrArg r (Equiv.swap_apply_right _ _)
    have reduce : Assignment k n g := by
      refine ⟨fun i hi => assign.1 _ (into i (by omega)),?_⟩
      intro t ht
      obtain ⟨i,hi,fi⟩ := assign.2 _ ht
      by_cases eq : i = d
      · subst i
        exact ⟨σ j,upto j hj ne,(congrArg f (inv j)).trans (same.trans fi)⟩
      · exact ⟨σ i,upto i hi eq,(congrArg f (inv i)).trans fi⟩
    obtain ⟨N,⟨A⟩⟩ := ih g s reduce
    have larger : ∃ M, Nonempty (Stage k (n+1) g s M) := by
      by_cases rail : g n = slotZ k
      · apply A.branch_rail reduce rail
        intro i hi fi
        rw [sn]
        exact low _ (into i (by omega)) (fi.trans (rail.symm.trans gn))
      · exact A.branch_off reduce (upto j hj ne)
          ((congrArg f (inv j)).trans (same.trans gn.symm)) rail
    obtain ⟨M,⟨Z⟩⟩ := larger
    have aligned := Z.reindex σ into (fun i hi => ⟨σ i,into i hi,inv i⟩)
    have back (h : ℕ → ℕ) : (h ∘ σ) ∘ σ = h := funext fun i => congrArg h (inv i)
    rw [show g ∘ σ = f from back f, show s ∘ σ = r from back r] at aligned
    exact ⟨_,aligned⟩

theorem frame_expands (k : ℕ) (hk : 1 ≤ k) (shape : FrameShape k) :
    Expands k := by
  intro n f r assign
  obtain ⟨N,⟨A⟩⟩ := stage_exists hk shape n f r assign
  exact ⟨N,A.finish hk⟩

end AllLevelsAPX
