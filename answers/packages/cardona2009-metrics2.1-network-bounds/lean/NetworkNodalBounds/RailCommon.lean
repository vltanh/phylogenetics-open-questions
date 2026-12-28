module

public import NetworkNodalBounds.RailDominators

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} (p : Fin n ≃ Fin n) {x y z : FamilyVertex n} {i j : Fin n}


theorem later (hn : 3 ≤ n) (lt : i.val < j.val) (s : sees x i) (h : Dom p x (tip j)) :
    x = root n := by
  rcases (dom_tip p hn _).mp h with rfl|d
  · have : j = i := s
    subst j;omega
  unfold parentTip at d
  split at d
  · omega
  split at d
  · rcases (dom_right p _).2 _ d with rfl|rfl
    · rfl
    have e : (last hn).val = n-3 := rfl
    simp [sees] at s
    omega
  rcases (dom_right p _).1 _ d with rfl|rfl|⟨l,rfl,e⟩
  · rfl
  · simp [sees] at s
    omega
  simp [sees] at s
  change l.val + 1 = j.val-1 at e
  omega

theorem prior_dom (hn : 3 ≤ n) (hi : i.val = 0)
    (s : sees x j) (hj : 0 < j.val) (h : Dom p x (tip i)) :
    x = root n ∨ ∃ k : St n, x = A k ∧ k.val + 2 ≤ j.val := by
  rcases (dom_tip p hn _).mp h with rfl|d
  · have : i = j := s
    subst j;omega
  rw [parentTip,dite_eq_left hi] at d
  rcases (dom_A p _).mp d with rfl|⟨k,rfl,_⟩
  · exact Or.inl rfl
  exact Or.inr ⟨k,rfl,by simp [sees] at s;omega⟩

theorem first_pair (hn : 3 ≤ n) (hi : (p i).val = 0) (hj : (p j).val = 1) :
    (familyNetwork p).IsLCSA i j (root n) := by
  refine ⟨⟨(valid p hn).1 _, (valid p hn).1 _,
    Or.inl ⟨(valid p hn).1 _, dominates_root _⟩⟩,fun x h => ?_⟩
  suffices x = root n by rw [this]; exact reaches_self _
  rcases h.2.2 with a|a
  · rcases prior_dom p hn hi ((reaches_iff p hn (i:=p j)).mp h.2.1)
      (by omega) a.2 with e|⟨_,_,_⟩
    · exact e
    omega
  exact later p hn (j:=p j) (by omega) ((reaches_iff p hn (i:=p i)).mp h.1) a.2

theorem first_other (hn : 3 ≤ n) (hi : (p i).val = 0) {k : St n}
    (hj : (p j).val = k.val + 2) :
    (familyNetwork p).IsLCSA i j (A k) := by
  have hd : Dom p (A k) (tip (p i)) := by
    apply (dom_tip p hn _).mpr
    right
    rw [parentTip,dite_eq_left hi]
    exact (dom_A p _).mpr (Or.inr ⟨_,rfl,by
      have h : (last hn).val = n-3 := rfl
      have := k.isLt
      omega⟩)
  have r := dominates_reaches (valid p hn) hd
  have r' := (reaches_iff p hn (x:=A k) (i:=p j)).mpr (by simp [sees,hj])
  refine ⟨⟨r,r',Or.inl ⟨r,hd⟩⟩,fun x h => ?_⟩
  rcases h.2.2 with a|a
  · rcases prior_dom p hn hi ((reaches_iff p hn (i:=p j)).mp h.2.1)
      (by omega) a.2 with e|⟨l,e,_⟩
    · rw [e];exact (valid p hn).1 _
    exact dominates_reaches (valid p hn) ((dom_A p _).mpr (Or.inr ⟨l,e,by omega⟩))
  rw [later p hn (j:=p j) (by omega) ((reaches_iff p hn (i:=p i)).mp h.1) a.2]
  exact (valid p hn).1 _


theorem others (hn : 3 ≤ n) {k : St n} (hi : (p i).val = k.val + 1)
    (lt : (p i).val < (p j).val) :
    (familyNetwork p).IsLCSA i j (B k) := by
  have pa : parentTip hn (p i) = B k := by
    have := k.isLt
    unfold parentTip
    split_ifs
    · omega
    · omega
    congr 1
    exact Fin.ext (by simp [hi])
  have hd : Dom p (B k) (tip (p i)) :=
    (dom_tip p hn _).mpr (Or.inr (pa.symm ▸ dominates_self _))
  have r := dominates_reaches (valid p hn) hd
  have r' := (reaches_iff p hn (x:=B k) (i:=p j)).mpr (by simp [sees]; omega)
  refine ⟨⟨r,r',Or.inl ⟨r,hd⟩⟩,fun x h => ?_⟩
  rcases h.2.2 with a|a
  · rcases (dom_tip p hn (p i)).mp a.2 with e|d
    · have s := (reaches_iff p hn (i:=p j)).mp h.2.1
      rw [e] at s
      have : p i = p j := s
      rw [this] at lt
      omega
    rw [pa] at d
    exact dominates_reaches (valid p hn) d
  rw [later p hn lt ((reaches_iff p hn (i:=p i)).mp h.1) a.2]
  exact (valid p hn).1 _

theorem symmetric {N : Network n} {a : N.Vertex} (h : N.IsLCSA i j a) :
    N.IsLCSA j i a := by
  exact ⟨⟨h.1.2.1,h.1.1,h.1.2.2.symm⟩,fun x hx => h.2 x ⟨hx.2.1,hx.1,hx.2.2.symm⟩⟩

theorem entries (hn : 3 ≤ n) (lt : (p i).val < (p j).val) :
    (familyNetwork p).split i j = familySplit n (p i).val (p j).val ∧
    (familyNetwork p).split j i = familySplit n (p j).val (p i).val := by
  by_cases hi : (p i).val = 0
  · by_cases hj : (p j).val = 1
    · have h := first_pair p hn hi hj
      rw [split_at p hn h,split_at p hn (symmetric h)]
      simp [cost,familySplit,hi,hj]
    let k : St n := ⟨(p j).val-2,by omega⟩
    have e : (p j).val = k.val+2 := by dsimp [k]; omega
    have h := first_other p hn hi e
    rw [split_at p hn h,split_at p hn (symmetric h)]
    simp [cost,familySplit,hi,tail]
    split_ifs <;> omega
  let k : St n := ⟨(p i).val-1,by omega⟩
  have e : (p i).val = k.val+1 := by dsimp [k]; omega
  have h := others p hn e lt
  rw [split_at p hn h,split_at p hn (symmetric h)]
  simp [cost,familySplit,hi,tail]
  split_ifs <;> omega

end Family

theorem family_split_formula {n : ℕ} (hn : 3 ≤ n) (p : Fin n ≃ Fin n)
    (i j : Fin n) (hij : i ≠ j) :
    (familyNetwork p).split i j = familySplit n (p i).val (p j).val := by
  have h : (p i).val ≠ (p j).val := fun e => hij (p.injective (Fin.ext e))
  rcases lt_or_gt_of_ne h with a|a
  · exact (Family.entries p hn a).1
  exact (Family.entries p hn a).2

end NetworkNodalBoundsChallenge
