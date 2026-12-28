module

public import GallCoverage.TightDefs
public import GallCoverage.Cosets

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

variable {X S G : Type*} [Group G] [Fintype G] [MulAction G S]
    {f t : X → S} {M : Finset X}

omit [Fintype G] in
lemma reject_one [DecidableEq X] (fits : properFits G f t M)
    (bad : ¬ ∃ g : G, aligns f t M g) (x : X) (hx : x ∈ M) :
    ∃ g : G, aligns f t (M.erase x) g ∧ g • f x ≠ t x := by
  obtain ⟨g,hg⟩ := fits _ (erase_ssubset hx)
  refine ⟨g,hg,fun e => bad ⟨g,?_⟩⟩
  intro y hy
  by_cases eq : y = x
  · exact eq.symm ▸ e
  exact hg y (mem_erase.mpr ⟨eq,hy⟩)

lemma tail_budget (fits : properFits G f t M)
    (bad : ¬ ∃ g : G, aligns f t M g) (B : Finset X) (sb : B ⊂ M) (n : ℕ)
    (size : B.card + n + 1 = M.card) : 2^n ≤ (alignments G f t B).card := by
  classical
  induction n generalizing B with
  | zero =>
    obtain ⟨g,hg⟩ := fits B sb
    rw [pow_zero]
    exact card_pos.mpr ⟨g,(mem_alignment ..).mpr hg⟩
  | succ n ih =>
    obtain ⟨x,hx,nx⟩ := (Finset.ssubset_iff_of_subset sb.1).mp sb
    obtain ⟨g,hg,ne⟩ := reject_one fits bad x hx
    have cb := card_insert_of_notMem nx
    have sub := insert_subset_iff.mpr ⟨hx,sb.1⟩
    have strict := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => by
      have := congrArg Finset.card h
      omega⟩
    have first := ih _ strict (by omega)
    have step := half_step f t B (insert x B) (subset_insert ..) g
      (fun y hy => hg y (mem_erase.mpr ⟨fun e => nx (e ▸ hy),sb.1 hy⟩))
      (fun h => ne (h _ (mem_insert_self ..)))
    rw [Nat.pow_succ]
    omega

lemma fiber_bound (f t : X → S) (x : X) (g h : G) (hg : g • f x = t x)
    [DecidableEq S] :
    (alignments G f t {x}).card ≤ #{k : G | k • f x = h • f x} := by
  classical
  refine card_le_card_of_injOn (fun k => h * g⁻¹ * k) ?_ (fun _ _ _ _ eq => mul_left_cancel eq)
  intro k hk
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [mul_smul,(mem_alignment ..).mp hk x (mem_singleton_self _),←hg,mul_smul,inv_smul_smul]

/-- `lem:critical` -/
theorem critical_orbit {X G S : Type*} [Group G] [Fintype G] [MulAction G S]
    (f t : X → S) (M : Finset X) (q : ℕ) (size : M.card = q+2)
    (bound : Fintype.card G ≤ 2^(q+1)) (fits : properFits G f t M)
    (bad : ¬ ∃ g : G, aligns f t M g) (x : X) (hx : x ∈ M) :
    doubleOrbit G (f x) := by
  classical
  let p (g : G) := g • f x
  let A := univ.image p
  have small : ({x} : Finset X) ⊂ M := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx, fun e => ?_⟩
    rw [←e,card_singleton] at size
    omega
  obtain ⟨g,hg⟩ := fits _ small
  have hit : p g = t x := hg x (mem_singleton_self x)
  obtain ⟨k,_,fail⟩ := reject_one fits bad x hx
  have low : 2 ≤ A.card := by
    have h : ({p g,p k} : Finset S) ⊆ A := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
    have ne : p g ≠ p k := fun e => fail (e.symm.trans hit)
    exact (card_pair ne).symm.le.trans (card_le_card h)
  have budget := tail_budget fits bad _ small q (by rw [card_singleton]; omega)
  have cap : A.card * 2^q ≤ Fintype.card G := calc
    _ = ∑ _ ∈ A, 2^q := by simp
    _ ≤ ∑ u ∈ A, #{k : G | p k = u} := by
      refine sum_le_sum ?_
      intro u hu
      obtain ⟨h,_,rfl⟩ := mem_image.mp hu
      exact budget.trans (fiber_bound f t x g h hit)
    _ ≤ Fintype.card G := by
      exact (sum_card_fiberwise_eq_card_filter univ A p).le.trans (card_le_univ _)
  have cap' := cap.trans bound
  rw [Nat.pow_succ,Nat.mul_comm (2^q)] at cap'
  exact le_antisymm (Nat.le_of_mul_le_mul_right cap' (Nat.pow_pos (by decide))) low

/-- `lem:critical` -/
theorem distinct_stabilizers {X G S : Type*} [Group G] [MulAction G S]
    (f t : X → S) (M : Finset X) (large : 3 ≤ M.card)
    (fits : properFits G f t M) (bad : ¬ ∃ g : G, aligns f t M g)
    (x y : X) (hx : x ∈ M) (hy : y ∈ M) (ne : x ≠ y) :
    ¬ sameStabilizer G (f x) (f y) := by
  classical
  have pair : ({x,y} : Finset X) ⊂ M := by
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩, fun e => ?_⟩
    rw [←e,card_pair ne] at large
    omega
  obtain ⟨a,ha⟩ := fits _ pair
  obtain ⟨b,hb,fail⟩ := reject_one fits bad x hx
  intro same
  have fix : (a⁻¹ * b) • f y = f y := by
    rw [mul_smul,hb y (mem_erase.mpr ⟨ne.symm,hy⟩),←ha y (by simp),inv_smul_smul]
  have z := (same _).mpr fix
  have zz := congrArg (a • ·) z
  rw [←mul_smul,mul_inv_cancel_left,ha x (by simp)] at zz
  exact fail zz

end GallCoverageProof
