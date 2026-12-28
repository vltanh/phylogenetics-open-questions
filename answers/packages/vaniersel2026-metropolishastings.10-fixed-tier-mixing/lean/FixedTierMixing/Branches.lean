module

public import FixedTierMixing.Safe
public import FixedTierMixing.ForkDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {A B : ArcBag} {L : Finset ℕ} {u x y z : ℕ}

lemma directed_join (d : Directed A x y) (e : Directed A y z) : Directed A x z := by
  induction e with
  | refl => exact d
  | next _ last ih => exact .next ih last

lemma directed_first (d : Directed A x y) (ne : x ≠ y) :
    ∃ z, (x,z) ∈ A ∧ Directed A z y := by
  induction d with
  | refl => exact False.elim (ne rfl)
  | @next v w _ last ih =>
    by_cases h : x = v
    · subst v
      exact ⟨_,last,.refl _⟩
    obtain ⟨u,e,path⟩ := ih h
    exact ⟨_,e,.next path last⟩

lemma dead_tip (terminal : noExit A x) (absent : x ∉ L) : ¬ Live A L x := by
  rintro ⟨v,hv,d⟩
  obtain ⟨z,e,_⟩ := directed_first d (fun eq => absent (eq.symm ▸ hv))
  exact terminal z e

lemma live_child (split : x ∉ L) (h : Live A L x) :
    ∃ z, (x,z) ∈ A ∧ Live A L z := by
  obtain ⟨v,hv,d⟩ := h
  obtain ⟨z,e,path⟩ := directed_first d (fun eq => split (eq.symm ▸ hv))
  exact ⟨_,e,v,hv,path⟩

lemma directed_map (f : ℕ → ℕ) (e : ∀ i j, (i,j) ∈ A → Directed B (f i) (f j))
    (p : Directed A x y) : Directed B (f x) (f y) := by
  induction p with
  | refl => exact .refl _
  | next _ edge ih => exact directed_join ih (e _ _ edge)

lemma tip_parent (ordinary : x ∈ L) (e : (y,x) ∈ A)
    (safe : x ∉ hazards A L) : Fork A L y := by
  intro c h
  by_contra dead
  exact safe (mem_filter.mpr ⟨ordinary,y,c,e,h,dead⟩)

/-- `lem:blocked` -/
theorem marker_cherry (A : ArcBag) (L : Finset ℕ) (p t m d : ℕ)
    (capacity : (A.map Prod.fst).count t ≤ 2)
    (pt : (p,t) ∈ A) (tm : (t,m) ∈ A) (td : (t,d) ∈ A) (ne : m ≠ d)
    (t0 : t ∉ L) (m0 : m ∉ L) (d0 : d ∉ L)
    (stopM : noExit A m) (stopD : noExit A d) : ¬ Fork A L p := by
  intro live
  obtain ⟨y,ty,hy⟩ := live_child t0 (live t pt)
  have ym : y ≠ m := fun eq => dead_tip stopM m0 (eq ▸ hy)
  have yd : y ≠ d := fun eq => dead_tip stopD d0 (eq ▸ hy)
  exact ne (binary_child capacity tm td ty (Ne.symm ym) (Ne.symm yd))

end FixedTierMixing.Proof
