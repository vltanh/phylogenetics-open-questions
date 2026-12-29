module

public import NearStack.WitnessSeven

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Witness

set_option maxHeartbeats 1600000

variable {N : Network} {A : Finset Arc} {u v w x y z : ℤ}

variable {a c : ℤ}

abbrev rest : Finset ℤ := {0,1,2,3}

lemma in_rest (h : x ∈ rest) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  simpa only [rest,mem_insert,mem_singleton] using h

lemma witness45 (hx : x ∈ rest) : witnessSeven.HasTriple 4 5 x := by
  rcases in_rest hx with rfl|rfl|rfl|rfl
  · apply clusterSeven12456.triple <;> decide +kernel
  · apply clusterSeven03456.triple <;> decide +kernel
  · apply clusterSeven03456.triple <;> decide +kernel
  apply clusterSeven12456.triple <;> decide +kernel

lemma witness46 (hx : x ∈ rest) :
    witnessSeven.HasTriple 4 x 6 ∧ witnessSeven.HasTriple 4 x 5 ∧ witnessSeven.HasTriple 6 x 5 := by
  rcases in_rest hx with rfl|rfl|rfl|rfl
  · refine ⟨?_,?_,?_⟩
    · apply clusterSeven034.triple <;> decide +kernel
    · apply clusterSeven034.triple <;> decide +kernel
    apply clusterSeven0346.triple <;> decide +kernel
  · refine ⟨?_,?_,?_⟩
    · apply clusterSeven124.triple <;> decide +kernel
    · apply clusterSeven124.triple <;> decide +kernel
    apply clusterSeven1246.triple <;> decide +kernel
  · refine ⟨?_,?_,?_⟩
    · apply clusterSeven124.triple <;> decide +kernel
    · apply clusterSeven124.triple <;> decide +kernel
    apply clusterSeven1246.triple <;> decide +kernel
  refine ⟨?_,?_,?_⟩
  · apply clusterSeven034.triple <;> decide +kernel
  · apply clusterSeven034.triple <;> decide +kernel
  apply clusterSeven0346.triple <;> decide +kernel

lemma witness56 (hx : x ∈ rest) :
    witnessSeven.HasTriple 5 x 6 ∧ witnessSeven.HasTriple 5 x 4 ∧ witnessSeven.HasTriple 6 x 4 := by
  rcases in_rest hx with rfl|rfl|rfl|rfl
  · refine ⟨?_,?_,?_⟩
    · apply clusterSeven035.triple <;> decide +kernel
    · apply clusterSeven035.triple <;> decide +kernel
    apply clusterSeven0356.triple <;> decide +kernel
  · refine ⟨?_,?_,?_⟩
    · apply clusterSeven125.triple <;> decide +kernel
    · apply clusterSeven125.triple <;> decide +kernel
    apply clusterSeven1256.triple <;> decide +kernel
  · refine ⟨?_,?_,?_⟩
    · apply clusterSeven125.triple <;> decide +kernel
    · apply clusterSeven125.triple <;> decide +kernel
    apply clusterSeven1256.triple <;> decide +kernel
  refine ⟨?_,?_,?_⟩
  · apply clusterSeven035.triple <;> decide +kernel
  · apply clusterSeven035.triple <;> decide +kernel
  apply clusterSeven0356.triple <;> decide +kernel

lemma either_anchor (hx : x ∈ rest) (hy : y ∈ rest) (ne : x ≠ y)
    (ht : witnessSeven.HasTriple 6 x y) :
    witnessSeven.HasTriple 4 x y ∨ witnessSeven.HasTriple 5 x y := by
  rcases in_rest hx with rfl|rfl|rfl|rfl
  · right
    rcases in_rest hy with rfl|rfl|rfl|rfl
    · contradiction
    all_goals apply clusterSeven05.triple <;> decide +kernel
  · left
    rcases in_rest hy with rfl|rfl|rfl|rfl
    · apply clusterSeven124.triple <;> decide +kernel
    · contradiction
    · exact False.elim (no61 ht)
    apply clusterSeven124.triple <;> decide +kernel
  · left
    rcases in_rest hy with rfl|rfl|rfl|rfl
    · apply clusterSeven24.triple <;> decide +kernel
    · apply clusterSeven24.triple <;> decide +kernel
    · contradiction
    apply clusterSeven24.triple <;> decide +kernel
  left
  rcases in_rest hy with rfl|rfl|rfl|rfl
  · apply clusterSeven34.triple <;> decide +kernel
  · apply clusterSeven34.triple <;> decide +kernel
  · apply clusterSeven34.triple <;> decide +kernel
  contradiction

lemma seven_weak (h : (a = 4 ∧ c = 5) ∨ (a = 5 ∧ c = 4)) :
    WeakCandidate witnessSeven a 6 {c} := by
  refine ⟨singleton_nonempty _,?_,?_,?_⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  · intro d hd x hx
    have he := mem_singleton.mp hd
    subst d
    obtain ⟨hl,h'⟩ := mem_sdiff.mp hx
    rw [mem_insert,mem_singleton] at h'
    have hn : 6 ≠ x := by tauto
    have hn' : c ≠ x := by tauto
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨clusterSeven56.triple ?_ ?_ ?_ hl ?_ ?_ ?_,no45⟩
      · decide
      · decide +kernel
      · decide +kernel
      · decide
      · decide
      rw [leavesSeven] at hl
      simp only [mem_insert,mem_singleton] at hl ⊢
      omega
    refine ⟨clusterSeven46.triple ?_ ?_ ?_ hl ?_ ?_ ?_,fun h' => no45 (tswap h')⟩
    · decide
    · decide +kernel
    · decide +kernel
    · decide
    · decide
    rw [leavesSeven] at hl
    simp only [mem_insert,mem_singleton] at hl ⊢
    omega
  intro d hd e he hn
  exact False.elim (hn ((mem_singleton.mp hd).trans (mem_singleton.mp he).symm))

lemma seven_wrong (ha : a = 4 ∨ a = 5) (W : Finset ℤ) : ¬ FullCandidate witnessSeven a 6 W := by
  rintro ⟨hw,_,_,h₅⟩
  have h₁ (x : ℤ) (hx : x ∈ rest) : witnessSeven.HasTriple a x 6 := by
    rcases ha with rfl|rfl
    · exact (witness46 hx).1
    exact (witness56 hx).1
  have small (c : ℤ) (hc : c ∈ W) : (a = 4 ∧ c = 5) ∨ (a = 5 ∧ c = 4) := by
    obtain ⟨hc',hn⟩ := mem_sdiff.mp (hw.2.1 hc)
    rw [leavesSeven] at hc'
    have na : a ∉ W := fun hm => (mem_sdiff.mp (hw.2.1 hm)).2 (by simp)
    have ham : a ∈ witnessSeven.leaves \ insert 6 W := by
      rw [leavesSeven]
      simp only [mem_sdiff,mem_insert,mem_singleton,na]
      rcases ha with rfl|rfl <;> simp
    have nr : c ∉ rest := fun h => (hw.2.2.1 c hc a ham).2 (h₁ c h)
    simp only [rest,mem_insert,mem_singleton] at nr hc' hn
    omega
  obtain ⟨c,hc⟩ := hw.1
  have case' := small c hc
  have hz : (0 : ℤ) ∈ witnessSeven.leaves \ insert a (insert 6 W) := by
    have hn : (0 : ℤ) ∉ W := fun h => by have := small 0 h; omega
    rw [leavesSeven]
    simp only [mem_sdiff,mem_insert,mem_singleton,hn]
    rcases ha with rfl|rfl <;> simp
  have all : ∀ x ∈ witnessSeven.leaves \ insert a (insert 6 W),
      witnessSeven.HasTriple a c x := by
    intro x hx
    rw [leavesSeven] at hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have ne : x ≠ c := fun he => hx' (by simp [he,hc])
    simp only [mem_insert,mem_singleton] at hx hx'
    have hr : x ∈ rest := by
      simp only [rest,mem_insert,mem_singleton]
      omega
    rcases case' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact witness45 hr
    exact tswap (witness45 hr)
  exact (h₅ c hc all 0 hz).2 (h₁ 0 (by decide))

end Witness
end NearStackProof
