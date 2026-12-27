module
public import ArityThreshold.Allocation
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

theorem local_test {d : ℕ} (R : Fin d → Fin d → Prop) (base : ℕ) (hle : base ≤ 1) :
    width R base ≤ 1 ↔ clear R := by
  rw [width_iff]
  constructor
  · rintro ⟨_,w⟩ i j e
    exact card_le_one.mp (w i) i (mem_filter.mpr ⟨mem_univ _,.refl⟩)
      j (mem_filter.mpr ⟨mem_univ _,.single e⟩)
  intro h
  refine ⟨hle,fun i => card_le_one.mpr ?_⟩
  have f (v) (p : Reach R i v) : i = v := by
    induction p with
    | refl => rfl
    | tail _ e ih => exact ih.trans (h _ _ e)
  exact fun _ hu _ hv => (f _ (mem_filter.mp hu).2).symm.trans (f _ (mem_filter.mp hv).2)

theorem all_linked {d : ℕ} (R : Fin d → Fin d → Prop) (h : linked R)
    (pos : 1 ≤ d) : width R 1 = d := by
  have full (i) : univ.filter (Reach R i) = univ :=
    filter_true_of_mem (fun j _ => h i j)
  have eq (i) : (univ.filter (Reach R i)).card = d := by simp [full]
  apply le_antisymm
  · exact (width_iff _ _).mpr ⟨pos,fun i => (eq i).le⟩
  let j : Fin d := ⟨0,pos⟩
  exact (eq j).ge.trans (((width_iff R 1).mp le_rfl).2 j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem extension_counts : histogram 0 = 9 ∧ histogram 1 = 417 ∧ histogram 2 = 6 := by
  decide +kernel

theorem exceptional_codes (c i j : ℕ) :
    codeLevel c i j = 2 ↔ c = 0 ∧ 9 ≤ i ∧ 9 ≤ j ∧ i ≠ j := by
  unfold codeLevel
  split_ifs <;> simp_all
  omega

theorem core_maximum {m t f : ℕ} (hm : 2 ≤ m) (ht : t ≤ 2*m-1) (hf : f ≤ m-2) :
    t.choose 2 + 2*f ≤ 2*m^2-m-3 := by
  have sz : (2*m-1).choose 2 = 2*m^2-3*m+1 := by
    rw [Nat.choose_two_right]
    have s : (2*m-1)*(2*m-1-1)+6*m = 4*m^2+2 := by
      have e := Nat.sub_add_cancel (by omega : 1 ≤ 2*m)
      have f := Nat.sub_add_cancel (by omega : 1 ≤ 2*m-1)
      nlinarith
    have v : 3*m ≤ 2*m^2 := by nlinarith
    omega
  have le := Nat.choose_le_choose 2 ht
  have v : 3*m ≤ 2*m^2 := by nlinarith
  omega

end ArityThreshold
