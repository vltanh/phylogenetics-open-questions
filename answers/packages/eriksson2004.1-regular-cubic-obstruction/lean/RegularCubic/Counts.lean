module

public import RegularCubic.Model

@[expose] public section

open scoped BigOperators

namespace RegularCubic

theorem face_characterization {edges : ℕ} (parent : Parents edges) (σ : State edges) :
    column parent σ 1 = 0 ↔ ∀ e, σ e.succ = 1 → σ (parent e) = 1 := by
  unfold column
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h e hc
    have hn := h e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_one] at hn
    apply Fin.ext
    simp only [Fin.val_one]
    have hcm : (σ e.succ).val = 1 := by simpa using congrArg Fin.val hc
    have hp := (σ (parent e)).isLt
    omega
  · intro hface e hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_one] at hm
    have hpc := (σ (parent e)).isLt
    have hcc := (σ e.succ).isLt
    have hc : σ e.succ = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
    have hp : (σ (parent e)).val = 1 := by simpa using congrArg Fin.val (hface e hc)
    omega

theorem face_child_count {edges : ℕ} (parent : Parents edges) (σ : State edges)
    (hf : column parent σ 1 = 0) :
    column parent σ 3 = (Finset.univ.filter fun e : Fin edges => σ e.succ = 1).card := by
  unfold column
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hv : (3 : Fin 4).val = 3 := rfl
  rw [hv]
  constructor
  · intro h
    have hpc := (σ (parent e)).isLt
    have hcc := (σ e.succ).isLt
    exact Fin.ext (by simp only [Fin.val_one]; omega)
  · intro hc
    have hcm : (σ e.succ).val = 1 := by simpa using congrArg Fin.val hc
    have hpm : (σ (parent e)).val = 1 := by
      simpa using congrArg Fin.val ((face_characterization parent σ).mp hf e hc)
    omega

theorem parent_one_count {edges : ℕ} (parent : Parents edges) (σ : State edges) :
    column parent σ 2 + column parent σ 3 =
      (Finset.univ.filter fun e : Fin edges => σ (parent e) = 1).card := by
  unfold column
  let a := Finset.univ.filter (fun e : Fin edges =>
    2 * (σ (parent e)).val + (σ e.succ).val = 2)
  let b := Finset.univ.filter (fun e : Fin edges =>
    2 * (σ (parent e)).val + (σ e.succ).val = 3)
  have ha : (2 : Fin 4).val = 2 := rfl
  have hb : (3 : Fin 4).val = 3 := rfl
  rw [ha, hb]
  change a.card + b.card = _
  have hd : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    simp only [a, b, Finset.mem_filter] at he hf
    omega
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext e
  simp only [a, b, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpc := (σ (parent e)).isLt
  have hcc := (σ e.succ).isLt
  constructor
  · intro h
    exact Fin.ext (by simp only [Fin.val_one]; omega)
  · intro h
    have hp : (σ (parent e)).val = 1 := by simpa using congrArg Fin.val h
    omega

end RegularCubic
