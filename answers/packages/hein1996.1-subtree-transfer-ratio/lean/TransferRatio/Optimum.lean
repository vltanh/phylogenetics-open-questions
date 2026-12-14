module
public import TransferRatio.Attach
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


theorem singles (s : t.labels = u.labels) :
    IsAF t u (t.labels.image fun x => ({x} : Block)) := by
  refine ⟨s,?_,?_,?_⟩
  · ext x
    simp
  · intro b i
    obtain ⟨a,j,rfl⟩ := mem_image.mp i
    exact ⟨by simp,(singleton_restriction j).trans (singleton_restriction (s ▸ j : a ∈ u.labels)).symm⟩
  intro b i c j ne
  obtain ⟨x,k,rfl⟩ := mem_image.mp i
  obtain ⟨y,l,rfl⟩ := mem_image.mp j
  refine ⟨?_,fun v a e => ne (((span_one k).mp a).symm.trans ((span_one l).mp e)),?_⟩
  · simpa using ne
  intro v a e
  exact ne (((span_one (show x ∈ u.labels from s ▸ k)).mp a).symm.trans
    ((span_one (show y ∈ u.labels from s ▸ l)).mp e))

theorem least (s : t.labels = u.labels) :
    ∃ p : Forest, IsAF t u p ∧ optimum t u = p.card - 1 :=
  Nat.sInf_mem (s := {k : ℕ | ∃ p : Forest, IsAF t u p ∧ k = p.card - 1})
    ⟨_,_,singles s,rfl⟩

theorem IsAF.lower (h : IsAF t u p) : optimum t u ≤ p.card - 1 :=
  Nat.sInf_le (s := {k : ℕ | ∃ p : Forest, IsAF t u p ∧ k = p.card - 1}) ⟨_,h,rfl⟩

theorem marker_bounds (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    optimum t u ≤ optimum (t.mark n) (u.mark n) ∧
    optimum (t.mark n) (u.mark n) ≤ optimum t u + 1 := by
  have d := ht.2.trans hu.2.symm
  constructor
  · obtain ⟨q,h,e⟩ := least (show (t.mark n).labels = (u.mark n).labels by simp [d])
    obtain ⟨p,i,w⟩ := marked_cases ht hu h
    have y := i.lower
    rcases w with rfl|⟨b,j,_,_,rfl⟩
    · rw [free_card ht.fresh i] at e
      omega
    rw [attach_card ht.fresh i j] at e
    omega
  obtain ⟨p,i,e⟩ := least d
  have y := ((free_iff ht.fresh d i.2.1).mpr i).lower
  rw [free_card ht.fresh i] at y
  omega

theorem equality_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    optimum (t.mark n) (u.mark n) = optimum t u ↔
      ∃ p : Forest, IsAF t u p ∧ p.card - 1 = optimum t u ∧
        ∃ b ∈ p, Visible t p b ∧ Visible u p b := by
  constructor
  · intro k
    have s := ht.2.trans hu.2.symm
    obtain ⟨q,h,e⟩ := least (show (t.mark n).labels = (u.mark n).labels by simp [s])
    obtain ⟨p,i,w⟩ := marked_cases ht hu h
    rcases w with rfl|⟨b,j,l,r,rfl⟩
    · have y := i.lower
      have m := card_pos.mpr i.ne
      rw [free_card ht.fresh i] at e
      omega
    rw [attach_card ht.fresh i j] at e
    exact ⟨_,i,e.symm.trans k,b,j,l,r⟩
  rintro ⟨p,i,w,b,j,l,r⟩
  have y := ((attach_iff n t u ht hu p i b j).mpr ⟨l,r⟩).lower
  rw [attach_card ht.fresh i j,w] at y
  exact le_antisymm y (marker_bounds n t u ht hu).1

end TransferRatio
