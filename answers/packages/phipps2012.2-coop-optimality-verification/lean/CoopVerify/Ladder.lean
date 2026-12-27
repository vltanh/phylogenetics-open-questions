module

public import CoopVerify.LadderDefs
public import CoopVerify.CoreDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {n b : ℕ} {i j k : Fin n} (R : Runs n b)

lemma Runs.between (h : i ≤ j) (m : j ≤ k) (t : R.zone i = R.zone k) :
    R.zone i = R.zone j := by
  exact (R.order h).antisymm ((R.order m).trans_eq t.symm)

lemma Runs.rising (h : i < j) (z : R.zone i = R.zone j) :
    liftPort i (R.mate i) < liftPort j (R.mate j) := by
  have aux : ∀ d : ℕ, ∀ t : i.val < d, ∀ l : d < n, R.zone i = R.zone ⟨d,l⟩ →
      liftPort i (R.mate i) < liftPort ⟨d,l⟩ (R.mate ⟨d,l⟩) := by
    intro d
    induction d with
    | zero => omega
    | succ d ih =>
      intro t l g
      by_cases u : i.val = d
      · exact R.step i ⟨d+1,l⟩ (congrArg Nat.succ u) g
      have z := R.between (i := i) (j := ⟨d,by omega⟩) (k := ⟨d+1,l⟩)
        (Fin.le_def.mpr (show i.val ≤ d by omega)) (Fin.le_def.mpr (Nat.le_succ d)) g
      exact lt_trans (ih (by omega) (by omega) z) (R.step _ _ rfl (z.symm.trans g))
  exact aux _ h j.isLt z

lemma Runs.equal_key (x : R.key i = R.key k) :
    R.zone i = R.zone k ∧ R.zone (R.mate i) = R.zone (R.mate k) ∧
      (i < R.mate i ↔ k < R.mate k) := by
  simpa [Runs.key] using x

lemma Runs.mates (h : i < j) (eq : R.key i = R.key j) : R.mate i < R.mate j := by
  obtain ⟨z,_,s⟩ := R.equal_key eq
  have t := R.rising h z
  unfold liftPort at t
  split_ifs at t <;> omega

lemma Runs.convex (h : i < j) (m : j < k) (eq : R.key i = R.key k) :
    R.key i = R.key j := by
  obtain ⟨z,p,s⟩ := R.equal_key eq
  have t := R.between h.le m.le z
  have a := R.rising h t
  have c := R.rising m (t.symm.trans z)
  unfold liftPort at a c
  have u : R.mate i < R.mate j ∧ R.mate j < R.mate k ∧
      (i < R.mate i ↔ j < R.mate j) := by
    split_ifs at a c <;> omega
  simp [Runs.key,t,R.between u.1.le u.2.1.le p,u.2.2]

lemma Runs.reverse_key (i : Fin n) : R.key (R.mate i) = opposite (R.key i) := by
  have := R.distinct i
  unfold key opposite
  rw [R.back]
  rcases this.lt_or_gt with h|h <;> simp [h,not_lt.mpr h.le]

lemma Runs.image (a : PortKey b) : (R.block a).image R.mate = R.block (opposite a) := by
  ext j
  simp [block]
  constructor
  · rintro ⟨i,t,rfl⟩
    rw [R.reverse_key,t]
  intro e
  exact ⟨R.mate j,by rw [R.reverse_key,e];simp [opposite],R.back _⟩

lemma Runs.width : (univ.image R.key).card ≤ b * (b * 2) := by
  simpa [PortKey] using card_le_univ (univ.image R.key)

lemma collision {V E D I : Type} {Q : CoreQuery V D I} {H : Supply V E}
    {r : D → List E} (h : Q.ok H r) (a b : D) (i : I)
    (x : Q.first a = Q.first b) (p : Q.left i a = Q.right i a)
    (q : Q.left i b = Q.right i b) : Q.left i a = Q.left i b := by
  obtain ⟨c,_,z⟩ := h.2 i
  have u := z a
  have v := z b
  rw [←p,x] at u
  rw [←q] at v
  simp [delta] at u v
  grind

end
end CoopVerify
