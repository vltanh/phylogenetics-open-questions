module

public import GallCoverage.SymmetryDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

variable {X G S : Type*} [Group G] [Fintype G] [MulAction G S]

lemma mem_alignment (f t : X → S) (A : Finset X) (g : G) :
    g ∈ alignments G f t A ↔ aligns f t A g := by simp [alignments]

/-- `lem:halving` -/
theorem half_step {X G S : Type*} [Group G] [Fintype G] [MulAction G S]
    (f t : X → S) (A B : Finset X) (ab : A ⊆ B)
    (h : G) (fits : aligns f t A h) (fails : ¬ aligns f t B h) :
    2 * (alignments G f t B).card ≤ (alignments G f t A).card := by
  classical
  let U := alignments G f t A
  let V := alignments G f t B
  by_cases emp : V = ∅
  · rw [show alignments G f t B = ∅ from emp]; simp
  obtain ⟨g,hg⟩ := ne_empty_iff_nonempty.mp emp
  have good := (mem_alignment ..).mp hg
  have sub : V ⊆ U := fun k hk => (mem_alignment ..).mpr
    (fun x hx => (mem_alignment ..).mp hk x (ab hx))
  have bound : V.card ≤ (U \ V).card := by
    refine card_le_card_of_injOn (fun k => h * g⁻¹ * k) ?_ (fun _ _ _ _ eq => mul_left_cancel eq)
    intro k hk
    have trans (x) (hx : x ∈ B) : (h * g⁻¹ * k) • f x = h • f x := by
      rw [mul_smul,(mem_alignment ..).mp hk x hx,←good x hx,mul_smul,inv_smul_smul]
    exact mem_sdiff.mpr ⟨(mem_alignment ..).mpr (fun x hx =>
      (trans x (ab hx)).trans (fits x hx)), fun hm => fails (fun x hx =>
        (trans x hx).symm.trans ((mem_alignment ..).mp hm x hx))⟩
  have sum := card_sdiff_add_card_eq_card sub
  change 2 * V.card ≤ U.card
  omega

lemma conflict_step [DecidableEq X] (f t : X → S) (M A : Finset X)
    (bad : ¬∃ g : G, aligns f t M g) (ok : ∃ h : G, aligns f t A h) :
    ∃ x ∈ M, 2 * (alignments G f t (insert x A)).card ≤ (alignments G f t A).card := by
  obtain ⟨h,ha⟩ := ok
  obtain ⟨x,hx,diff⟩ : ∃ x ∈ M, h • f x ≠ t x := by
    by_contra! e
    exact bad ⟨h,e⟩
  exact ⟨x,hx,half_step f t A (insert x A) (subset_insert ..) h ha
    (fun e => diff (e x (mem_insert_self ..)))⟩

lemma conflict_aux [DecidableEq X] (f t : X → S) (M : Finset X) (q : ℕ)
    (A : Finset X) (sub : A ⊆ M)
    (size : (alignments G f t A).card ≤ 2^q)
    (bad : ¬∃ g : G, aligns f t M g) :
    ∃ B ⊆ M, B.card ≤ q+1 ∧ ¬∃ g : G, aligns f t (B ∪ A) g := by
  induction q generalizing A with
  | zero =>
    by_cases ok : ∃ h : G, aligns f t A h
    case neg => exact ⟨∅,empty_subset _,by simp [ok]⟩
    obtain ⟨x,hx,bound⟩ := conflict_step f t M A bad ok
    refine ⟨{x},singleton_subset_iff.mpr hx,by simp,?_⟩
    rintro ⟨g,hg⟩
    have l := card_pos.mpr (show (alignments G f t (insert x A)).Nonempty from
      ⟨g,(mem_alignment ..).mpr (by simpa using hg)⟩)
    rw [Nat.pow_zero] at size
    omega
  | succ q ih =>
    by_cases ok : ∃ h : G, aligns f t A h
    case neg => exact ⟨∅,empty_subset _,by simp [ok]⟩
    obtain ⟨x,hx,bound⟩ := conflict_step f t M A bad ok
    rw [Nat.pow_succ] at size
    obtain ⟨B,bm,cB,fail⟩ := ih (insert x A) (insert_subset_iff.mpr ⟨hx,sub⟩) (by omega)
    refine ⟨insert x B,insert_subset_iff.mpr ⟨hx,bm⟩,(card_insert_le ..).trans
      (Nat.add_le_add_right cB _),?_⟩
    rw [insert_union,←union_insert]
    exact fail

/-- `thm:align` -/
theorem align_all {X G S : Type*} [Group G] [Fintype G] [MulAction G S]
    (f t : X → S) (M : Finset X) (q : ℕ) (size : Fintype.card G ≤ 2^q)
    (each : ∀ B ⊆ M, B.card ≤ q+1 → ∃ g : G, aligns f t B g) :
    ∃ g : G, aligns f t M g := by
  classical
  by_contra bad
  obtain ⟨B,bm,cB,fail⟩ := conflict_aux f t M q ∅ (empty_subset _)
    ((card_le_univ _).trans size) bad
  rw [union_empty] at fail
  exact fail (each B bm cB)

end GallCoverageProof
