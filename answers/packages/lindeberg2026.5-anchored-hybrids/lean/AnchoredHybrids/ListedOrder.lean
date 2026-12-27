module

public import AnchoredHybrids.RawDefs
public import AnchoredHybrids.Read

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X : Type*} [Fintype I] [DecidableEq I] [PartialOrder I] [DecidableLE I]
  {m : X → Finset I}

open scoped Classical

noncomputable def heightOf (p : Key I X) : ℕ :=
  if p.IsDiag then 0 else
    if h : ∃ i, p = rowKey i then (univ.filter (· ≤ Classical.choose h)).card + 1
    else Fintype.card I + 2

omit [Fintype I] [DecidableEq I] [PartialOrder I] [DecidableLE I] in
lemma key_inj {i j : I} (h : (rowKey i : Key I X) = rowKey j) : i = j := by
  rcases Sym2.eq_iff.mp h with ⟨he,_⟩ | ⟨he,_⟩
  · exact (Prod.mk.inj (Sum.inr.inj he)).1
  simp [anchor] at he

lemma height_row (i : I) :
    heightOf (rowKey i : Key I X) = (univ.filter (· ≤ i)).card + 1 := by
  have hn : ¬ (rowKey i : Key I X).IsDiag := by simp [rowKey,anchor]
  have h : ∃ j, (rowKey i : Key I X) = rowKey j := ⟨i,rfl⟩
  rw [heightOf,ite_eq_right hn,dite_eq_left h,← key_inj (Classical.choose_spec h)]

lemma away {i : I} {x : LeafLabel I X} (hn : i ∉ Augmented m x) (b : Bool) :
    x ≠ anchor i b := by
  rintro rfl
  exact hn (in_principal.mpr le_rfl)

lemma height_outside {i : I} {x : LeafLabel I X} (hn : i ∉ Augmented m x) :
    heightOf s(anchor i false,x) = Fintype.card I + 2 := by
  have hdiag : ¬ s(anchor i false,x).IsDiag :=
    fun h => away hn false (Sym2.mk_isDiag_iff.mp h).symm
  have missing : ¬ ∃ j, s(anchor i false,x) = rowKey j := by
    rintro ⟨j,hj⟩
    rcases Sym2.eq_iff.mp hj with ⟨he,k⟩ | ⟨he,_⟩
    · have ij : i = j := (Prod.mk.inj (Sum.inr.inj he)).1
      exact away hn true (ij ▸ k)
    simp [anchor] at he
  rw [heightOf,ite_eq_right hdiag,dite_eq_right missing]

lemma listed_height {p q : Key I X} (e : Listed m p q) : heightOf p < heightOf q := by
  cases e with
  | member i x _ =>
    rw [height_row]
    simp [heightOf]
  | exclude i x h =>
    rw [height_row,height_outside h]
    have := card_le_univ (univ.filter (· ≤ i))
    omega
  | above i j h =>
    rw [height_row,height_row]
    apply Nat.succ_lt_succ
    apply card_lt_card
    refine Finset.ssubset_def.mpr ⟨?_,?_⟩
    · exact fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans h.le⟩
    exact fun k => h.not_ge (mem_filter.mp (k (mem_filter.mpr ⟨mem_univ j,le_rfl⟩))).2

/-- `lem:forcing` -/
theorem listed_acyclic (m : X → Finset I) (p : Key I X) :
    ¬ TransGen (Listed m) p p := by
  have lt {x y : Key I X} (h : TransGen (Listed m) x y) : heightOf x < heightOf y := by
    induction h with
    | single e => exact listed_height e
    | tail _ e ih => exact lt_trans ih (listed_height e)
  exact fun h => lt_irrefl _ (lt h)

end Proof

end AnchoredHybridsDraft
