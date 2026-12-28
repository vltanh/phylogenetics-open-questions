module

public import LoanCriteria.Budget

@[expose] public section

namespace LoanCriteria

open scoped Classical

theorem boundary_test {E : Type*} (K : Finset (List (Finset (Row E)))) (b p l : ℕ) :
    Exact K b p l ↔ Boundary (Fits K) b p l := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f,?_,?_,?_⟩
    · intro i hi e
      have eq := h i p l hi.le le_rfl le_rfl e
      simp at eq
      omega
    · intro j hj e
      have eq := h b j l le_rfl hj.le le_rfl e
      simp at eq
      omega
    · intro k hk e
      have eq := h b p k le_rfl le_rfl hk.le e
      simp at eq
      omega
  · rintro ⟨f,hb,hp,hl⟩
    refine ⟨f,?_⟩
    rintro i j k ib jp kl ⟨T,ht,x,hx,hi,hj,hk⟩
    have ei := ib.eq_or_lt.resolve_right fun lt =>
      hb i lt ⟨T,ht,x,hx,hi,hj.trans jp,hk.trans kl⟩
    have ej := jp.eq_or_lt.resolve_right fun lt =>
      hp j lt ⟨T,ht,x,hx,hi.trans ib,hj,hk.trans kl⟩
    have ek := kl.eq_or_lt.resolve_right fun lt =>
      hl k lt ⟨T,ht,x,hx,hi.trans ib,hj.trans jp,hk⟩
    rw [ei,ej,ek]

theorem exact_frontier {E : Type*} (K : Finset (List (Finset (Row E)))) (b p l : ℕ) :
    Exact K b p l ↔ Fair (scores K) b p l := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨⟨i,j,k⟩,hs,hi,hj,hk⟩ := (fits_iff K b p l).mp f
    have keep (u v w) (hu : (u,v,w) ∈ scores K) (ub : u ≤ b) (vp : v ≤ p) (wl : w ≤ l) :=
      h u v w ub vp wl ((fits_iff K u v w).mpr ⟨_,hu,le_rfl,le_rfl,le_rfl⟩)
    exact ⟨keep i j k hs hi hj hk ▸ hs,keep⟩
  · rintro ⟨hs,keep⟩
    refine ⟨(fits_iff K b p l).mpr ⟨_,hs,le_rfl,le_rfl,le_rfl⟩,?_⟩
    intro u v w hu hv hw f
    obtain ⟨⟨i,j,k⟩,h,hi,hj,hk⟩ := (fits_iff K u v w).mp f
    have eq := keep i j k h (hi.trans hu) (hj.trans hv) (hk.trans hw)
    simp only [Prod.mk.injEq] at eq ⊢
    change i ≤ u at hi
    change j ≤ v at hj
    change k ≤ w at hk
    omega

theorem support_cap {A : Set (ℕ × ℕ)} (m : ℕ)
    (benchmark : ∃ k ≤ m, (k,m) ∈ A)
    (trim : ∀ p l, (p,l) ∈ A → ∃ i ≤ p, ∃ j ≤ l, (i,j) ∈ A ∧ i ≤ j) (p l : ℕ)
    (mem : (p,l) ∈ A) (minimal : ∀ i j, (i,j) ∈ A → i ≤ p → j ≤ l → i = p ∧ j = l) :
    p ≤ l ∧ p ≤ m := by
  obtain ⟨i,hi,j,hj,e,ij⟩ := trim p l mem
  obtain ⟨rfl,rfl⟩ := minimal i j e hi hj
  refine ⟨ij,?_⟩
  obtain ⟨k,hk,km⟩ := benchmark
  by_contra! bad
  have := minimal k m km (by omega) (by omega)
  omega

theorem simultaneous_minima (A : Finset Score) (B P L : ℕ)
    (minimum : ∀ s ∈ A, B ≤ s.1 ∧ P ≤ s.2.1 ∧ L ≤ s.2.2) :
    Within A B P L ↔ (B,P,L) ∈ A := by
  refine ⟨?_,fun h => ⟨_,h,le_rfl,le_rfl,le_rfl⟩⟩
  rintro ⟨⟨b,p,l⟩,e,hb,hp,hl⟩
  have h := minimum _ e
  simp only at hb hp hl h
  rwa [le_antisymm hb h.1,le_antisymm hp h.2.1,le_antisymm hl h.2.2] at e

end LoanCriteria
