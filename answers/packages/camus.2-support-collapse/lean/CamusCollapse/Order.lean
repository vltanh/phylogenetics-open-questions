module
public import CamusCollapse.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusCollapse
open Finset Filter
open scoped Classical

private lemma ranking (f : Vector) : ∃ σ, ranked f σ :=
  ⟨Tuple.sortDesc f, Tuple.antitone_sortDesc f (by decide : (0 : Label) ≤ 1),
    Tuple.antitone_sortDesc f (by decide : (1 : Label) ≤ 2)⟩

private lemma rank_range (f : Vector) (σ : Equiv.Perm Label) (h : ranked f σ)
    (i : Label) : f (σ 2) ≤ f i ∧ f i ≤ f (σ 0) := by
  obtain ⟨j,rfl⟩ := σ.surjective i
  fin_cases j
  · exact ⟨h.2.trans h.1,le_rfl⟩
  · exact ⟨h.2,h.1⟩
  · exact ⟨le_rfl,h.2.trans h.1⟩

private lemma first_two (σ : Equiv.Perm Label) (last : σ 2 = 2) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
  have cases : ∀ a b : Label, a ≠ b → a ≠ 2 → b ≠ 2 →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  apply cases _ _ (σ.injective.ne (by decide))
  · exact fun h => (σ.injective.ne (by decide : (0:Label) ≠ 2)) (h.trans last.symm)
  · exact fun h => (σ.injective.ne (by decide : (1:Label) ≠ 2)) (h.trans last.symm)

private lemma last_two (σ : Equiv.Perm Label) (first : σ 0 = 0) :
    (σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 1 = 2 ∧ σ 2 = 1) := by
  have cases : ∀ a b : Label, a ≠ b → a ≠ 0 → b ≠ 0 →
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
  apply cases _ _ (σ.injective.ne (by decide))
  · exact fun h => (σ.injective.ne (by decide : (1:Label) ≠ 0)) (h.trans first.symm)
  · exact fun h => (σ.injective.ne (by decide : (2:Label) ≠ 0)) (h.trans first.symm)

private lemma two_kept (t : ℝ) (f : Vector) (σ : Equiv.Perm Label) :
    keep t f σ = {0,1} ↔ σ 2 = 2 ∧ 0 < gap t f (σ 1) (σ 2) := by
  unfold keep
  constructor
  · intro eq
    split at eq
    · rename_i h
      refine ⟨?_,h⟩
      have missing : (2:Label) ∉ ({σ 0,σ 1} : Finset Label) := by rw [eq]; decide
      obtain ⟨i,hi⟩ := σ.surjective 2
      fin_cases i
      · exact (missing (mem_insert.mpr (Or.inl hi.symm))).elim
      · exact (missing (mem_insert.mpr (Or.inr (mem_singleton.mpr hi.symm)))).elim
      · exact hi
    · have h := congrArg Finset.card eq
      simp at h
  · rintro ⟨last,h⟩
    rw [ite_eq_left h]
    rcases first_two σ last with ⟨e₀,e₁⟩ | ⟨e₀,e₁⟩
    · rw [e₀,e₁]
    · rw [e₀,e₁]
      decide

private lemma one_kept (t : ℝ) (f : Vector) (σ : Equiv.Perm Label) :
    keep t f σ = {0} ↔ σ 0 = 0 ∧ gap t f (σ 1) (σ 2) ≤ 0 := by
  have ne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  unfold keep
  split
  · rename_i h
    have diff : ({σ 0,σ 1} : Finset Label) ≠ {0} := by
      intro eq
      have c := congrArg Finset.card eq
      simp [ne] at c
    simp [diff,h.not_ge]
  · rename_i h
    simp [le_of_not_gt h]

theorem pair_iff (t : ℝ) (f : Vector) (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ i, 0 ≤ f i) :
    allKeep t f {0, 1} ↔ paired t f := by
  constructor
  · intro h
    obtain ⟨σ,hs⟩ := ranking f
    obtain ⟨last,g⟩ := (two_kept t f σ).mp (h σ hs)
    have top : 0 < gap t f (σ 0) (σ 2) := by
      exact g.trans_le (sub_le_sub
        (mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht')) le_rfl)
    rcases first_two σ last with ⟨e₀,e₁⟩ | ⟨e₀,e₁⟩
    · rw [e₀,last] at top
      rw [e₁,last] at g
      exact ⟨top,g⟩
    · rw [e₀,last] at top
      rw [e₁,last] at g
      exact ⟨g,top⟩
  · intro hp σ hs
    have strict (i : Label) (h : 0 < gap t f i 2) : f 2 < f i := by
      unfold gap at h
      linarith only [h,mul_nonneg ht (hf i),mul_nonneg ht (hf 2)]
    have last : σ 2 = 2 := by
      have lo := (rank_range f σ hs 2).1
      rcases (show ∀ i : Label, i = 0 ∨ i = 1 ∨ i = 2 by decide) (σ 2) with e | e | e
      · rw [e] at lo
        exact ((strict 0 hp.1).not_ge lo).elim
      · rw [e] at lo
        exact ((strict 1 hp.2).not_ge lo).elim
      · exact e
    refine (two_kept t f σ).mpr ⟨last,?_⟩
    rcases first_two σ last with ⟨_,e⟩ | ⟨_,e⟩
    · rw [e,last]
      exact hp.2
    · rw [e,last]
      exact hp.1

theorem single_iff (t : ℝ) (f : Vector) (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : ∀ i, 0 ≤ f i) :
    allKeep t f {0} ↔ single t f := by
  constructor
  · intro h
    obtain ⟨σ,hs⟩ := ranking f
    obtain ⟨first,g⟩ := (one_kept t f σ).mp (h σ hs)
    have top : f (σ 1) < f (σ 0) := by
      by_contra! rev
      let τ := (Equiv.swap (0:Label) 1).trans σ
      have hτ : ranked f τ := by
        have a : τ 0 = σ 1 := by simp [τ]
        have b : τ 1 = σ 0 := by simp [τ]
        have c : τ 2 = σ 2 := by simp [τ,Equiv.swap_apply_def]
        unfold ranked
        rw [a,b,c]
        exact ⟨rev, hs.2.trans hs.1⟩
      have e := ((one_kept t f τ).mp (h τ hτ)).1
      have eq : σ 1 = σ 0 := by simpa [τ,first] using e
      exact (σ.injective.ne (by decide : (1:Label) ≠ 0)) eq
    have bottom := hs.2.trans_lt top
    have rev : gap t f (σ 2) (σ 1) ≤ 0 := by
      apply sub_nonpos.mpr
      exact (mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht')).trans
        (mul_le_mul_of_nonneg_right (by linarith) (hf _))
    rw [first] at top bottom
    rcases last_two σ first with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · simp only [e₁,e₂] at top bottom g rev
      exact ⟨top,bottom,g,rev⟩
    · simp only [e₁,e₂] at top bottom g rev
      exact ⟨bottom,top,rev,g⟩
  · rintro ⟨h₁,h₂,g₁,g₂⟩ σ hs
    have first : σ 0 = 0 := by
      have high := (rank_range f σ hs 0).2
      rcases (show ∀ i : Label, i = 0 ∨ i = 1 ∨ i = 2 by decide) (σ 0) with e | e | e
      · exact e
      · rw [e] at high
        exact (h₁.not_ge high).elim
      · rw [e] at high
        exact (h₂.not_ge high).elim
    refine (one_kept t f σ).mpr ⟨first,?_⟩
    rcases last_two σ first with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · rw [e₁,e₂]
      exact g₁
    · rw [e₁,e₂]
      exact g₂

end CamusCollapse
