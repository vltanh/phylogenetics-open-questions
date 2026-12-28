module
public import OrderlySplits.Closure
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

theorem independent.coord (h : independent F) (m : hasSide F A) :
    ∃ L : (α → α → ℝ) →ₗ[ℝ] ℝ, L (cut A) = 1 ∧
      ∀ ⦃U⦄, hasSide F U → cut A ≠ cut U → L (cut U) = 0 := by
  obtain ⟨i,e⟩ := m.column
  let C := fun j : F => cut j.val
  obtain ⟨f,t⟩ := (Finsupp.linearCombination ℝ C).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp h)
  have eq (j : F) : f (cut j.val) = Finsupp.single j 1 := by
    have q := DFunLike.congr_fun t (Finsupp.single j 1)
    rw [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] at q
    exact q
  refine ⟨(Finsupp.lapply i).comp f,?_,?_⟩
  · rw [← e,LinearMap.comp_apply,eq,Finsupp.lapply_apply,Finsupp.single_eq_same]
  intro U a n
  obtain ⟨j,b⟩ := a.column
  have ne : j ≠ i := by rintro rfl;exact n (e.symm.trans b)
  rw [← b,LinearMap.comp_apply,eq,Finsupp.lapply_apply]
  simp [Ne.symm ne]

omit [Fintype α] in
theorem sep_cut (x y : α) (h : (x ∈ A ↔ y ∈ A) ↔ ¬(x ∈ B ↔ y ∈ B)) :
    cut A ≠ cut B := by
  intro e
  have q : cut A x y = 0 ↔ cut B x y = 0 := by rw [e]
  simp only [cut_zero] at q
  tauto

theorem independent.forbid (h : independent F) (p : partition4 A B C D)
    (s : pairings F A B C) (a : hasSide F A) (b : hasSide F B)
    (c : hasSide F C) (d : hasSide F D) : False := by
  obtain ⟨x,hx⟩ := p.1
  obtain ⟨y,hy⟩ := p.2.1
  obtain ⟨z,hz⟩ := p.2.2.1
  obtain ⟨w,hw⟩ := p.2.2.2.1
  have i := parts p x
  have j := parts p y
  have k := parts p z
  have l := parts p w
  obtain ⟨L,m,n⟩ := h.coord a
  have e := congrArg L (circuit A B C D p)
  simp only [map_add,m,
    n b (sep_cut x z (by grind)),n c (sep_cut x y (by grind)),n d (sep_cut x y (by grind)),
    n s.1 (sep_cut x y (by rw [mem_union,mem_union];grind)),
    n s.2.1 (sep_cut x z (by rw [mem_union,mem_union];grind)),
    n s.2.2 (sep_cut x w (by rw [mem_union,mem_union];grind))] at e
  norm_num at e

theorem part_back (p : partition4 A B C D) : partition4 D C B A :=
  part_flip (part_swap (part_flip (part_swap p)))

theorem product_core (F : System α) (_hp : proper F) (hi : independent F) (ho : Closed F)
    (A B C D : Finset α) (h : partition4 A B C D) (present : pairings F A B C)
    (ab : A.card ≤ B.card) (bc : B.card ≤ C.card) (_cd : C.card ≤ D.card) :
    A.card * D.card ≤ B.card * C.card := by
  by_contra! k
  obtain ⟨s,t,u⟩ := present
  have ac := ab.trans bc
  have r := ho
  have sd := s.other
  rw [part_compl h,union_comm] at sd
  have td := t.other
  rw [part_compl (part_swap h),union_comm] at td
  have a := r.heavy h s t k
  have d := r.heavy (part_back h) sd td (by rwa [mul_comm C.card,mul_comm D.card])
  have b := r.heavy (part_turn (part_flip h)) (by rwa [union_comm]) u
    ((Nat.mul_le_mul_right _ ab).trans_lt (k.trans_le (Nat.mul_le_mul_right _ ab)))
  have c := r.heavy (part_turn (part_flip (part_swap h))) (by rwa [union_comm])
    (by rwa [union_comm]) (by
      have e : A.card * B.card ≤ B.card * C.card := by
        rw [mul_comm A.card];exact Nat.mul_le_mul_left _ ac
      exact e.trans_lt (k.trans_le (Nat.mul_le_mul_right _ ac)))
  exact hi.forbid h ⟨s,t,u⟩ a b c d

theorem product_bound (F : System α) (_hp : proper F) (hi : independent F) (ho : orderly F)
    (A B C D : Finset α) (h : partition4 A B C D) (present : pairings F A B C)
    (ab : A.card ≤ B.card) (bc : B.card ≤ C.card) (_cd : C.card ≤ D.card) :
    A.card * D.card ≤ B.card * C.card :=
  product_core F _hp hi ho.closed A B C D h present ab bc _cd

end OrderlySplits
