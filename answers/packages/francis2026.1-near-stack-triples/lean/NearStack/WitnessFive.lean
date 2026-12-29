module

public import NearStack.WitnessPaths

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Witness

set_option maxHeartbeats 1600000

variable {N : Network} {A : Finset Arc} {u v w x y z : ℤ}

lemma above1 (ha : witnessFive.Switching A) (h : ReflTransGen (rel A) u 1) :
    u = -1 ∨ u = -2 ∨ u = 1 := by
  simpa only [mem_insert,mem_singleton] using
    (upstream (S := {-1,-2,1}) (by decide +kernel) ha h (by decide))

lemma above2 (ha : witnessFive.Switching A) (h : ReflTransGen (rel A) u 2) :
    u = -1 ∨ u = -2 ∨ u = -3 ∨ u = -4 ∨ u = -7 ∨ u = 2 := by
  simpa only [mem_insert,mem_singleton] using
    (upstream (S := {-1,-2,-3,-4,-7,2}) (by decide +kernel) ha h (by decide))

lemma above03 (ha : witnessFive.Switching A) (h : ReflTransGen (rel A) u x)
    (hx : x = 0 ∨ x = 3) :
    u = -1 ∨ u = -3 ∨ u = -5 ∨ u = -6 ∨ u = 0 ∨ u = 3 := by
  simpa only [mem_insert,mem_singleton] using
    (upstream (S := {-1,-3,-5,-6,0,3}) (by decide +kernel) ha h
      (by rcases hx with rfl|rfl <;> decide))

lemma rootFive (ha : witnessFive.Switching A) (hx : x ∈ witnessFive.leaves) :
    ReflTransGen (rel A) (-1) x :=
  root_reach witnessFive rankFive orderFive (by decide +kernel) ha x (mem_filter.mp hx).1

lemma absent1 (hx : x = 0 ∨ x = 3) : ¬ witnessFive.HasTriple 1 x y := by
  rintro ⟨_,_,_,_,_,hy,A,u,ha,h₁,h₂,h₃⟩
  have e : u = -1 := by
    have ha' := above1 ha h₁
    have hb' := above03 ha h₂ hx
    omega
  subst u
  exact h₃ (rootFive ha hy)

lemma absent2 (hx : x = 0 ∨ x = 3) (hy : y = 0 ∨ y = 3) :
    ¬ witnessFive.HasTriple 2 x y := by
  rintro ⟨_,_,_,_,_,hz,A,u,ha,h₁,h₂,h₃⟩
  have e : u = -1 ∨ u = -3 := by
    have ha' := above2 ha h₁
    have hb' := above03 ha h₂ hx
    omega
  rcases e with rfl|rfl
  · exact h₃ (rootFive ha hz)
  have e₁ := forced (x := -3) (y := -5) ha (by decide +kernel) (by decide +kernel)
  apply h₃
  rcases hy with rfl|rfl
  · exact e₁.trans (forced ha (by decide +kernel) (by decide +kernel))
  have e₂ := forced (x := -5) (y := -6) ha (by decide +kernel) (by decide +kernel)
  exact (e₁.trans e₂).trans (forced ha (by decide +kernel) (by decide +kernel))

lemma absent142 : ¬ witnessFive.HasTriple 1 4 2 := by
  rintro ⟨_,_,_,_,_,hz,A,u,ha,h₁,h₂,h₃⟩
  rcases above1 ha h₁ with rfl|rfl|rfl
  · exact h₃ (rootFive ha hz)
  · have had : ((-2,-4) : Arc) ∈ A :=
      gate (S := {-2,1}) (by decide +kernel) ha h₂ (by decide) (by decide)
    have e₁ : ReflTransGen (rel A) (-2) (-4) := .single had
    have e₂ := forced (x := -4) (y := -7) ha (by decide +kernel) (by decide +kernel)
    exact h₃ ((e₁.trans e₂).trans (forced ha (by decide +kernel) (by decide +kernel)))
  exact (leaf_start (x := 1) (by decide +kernel) ha h₂ (by decide)) rfl

lemma five_leaves {x : ℤ} (hx : x ∈ witnessFive.leaves \ {1,2}) :
    witnessFive.HasTriple 1 2 x := by
  rw [leavesFive] at hx
  simp only [mem_sdiff,mem_insert,mem_singleton] at hx
  have he : x = 0 ∨ x = 3 ∨ x = 4 := by omega
  rcases he with rfl|rfl|rfl <;> apply clusterFive12.triple <;> decide +kernel

lemma five_test : FullCandidate witnessFive 1 2 {4} := by
  have ex {x : ℤ} (hx : x ∈ witnessFive.leaves \ insert 1 (insert 2 {4})) :
      x = 0 ∨ x = 3 := by
    rw [leavesFive] at hx
    simp only [mem_sdiff,mem_insert,mem_singleton] at hx
    omega
  refine ⟨⟨by decide +kernel,by decide +kernel,?_,?_⟩,?_,?_,?_⟩
  · intro c hc x hx
    obtain rfl := mem_singleton.mp hc
    refine ⟨?_,absent142⟩
    rw [leavesFive] at hx
    simp only [mem_sdiff,mem_insert,mem_singleton] at hx
    have he : x = 0 ∨ x = 1 ∨ x = 3 := by omega
    rcases he with rfl|rfl|rfl <;> apply clusterFive24.triple <;> decide +kernel
  · intro c hc d hd ne
    exact False.elim (ne ((mem_singleton.mp hc).trans (mem_singleton.mp hd).symm))
  · intro c hc x hx
    obtain rfl := mem_singleton.mp hc
    rcases ex hx with rfl|rfl <;> constructor <;> intro _ <;>
      apply clusterFive0234.triple <;> decide +kernel
  · intro x hx y hy _ hh
    exact False.elim (absent2 (ex hx) (ex hy) hh)
  · intro c _ _ x hx
    exact ⟨absent1 (ex hx),absent1 (ex hx)⟩

end Witness
end NearStackProof
