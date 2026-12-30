module

public import QuartetBlob.Lift

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable [NeZero n]

def avoid (e : Key n) : Switch := fun a =>
  decide (pos n (a/2) = e.1 ∨ pos n (a/2) = e.2)

lemma skip (e : Key n) (h : nontrivial e) (a : ℕ) (ha : a < 2*n) (odd : a%2 = 1) :
    pos n (lift (avoid e) a) ≠ e.1 ∧ pos n (lift (avoid e) a) ≠ e.2 := by
  have := pos_values (a/2) (show a/2 ≤ n by omega)
  have := pos_values (a/2+1) (show a/2 + 1 ≤ n by omega)
  unfold nontrivial at h
  simp only [lift,odd,avoid,decide_eq_true_eq,true_and]
  unfold Gap at *
  split
  · omega
  simp only [Nat.add_zero]
  omega

omit [NeZero n] in
lemma one_of_two {p q : Gap n} {e : Key n} (h : key p q = e) :
    (p = e.1 ∨ p = e.2) ∧ (q = e.1 ∨ q = e.2) := by
  subst e
  unfold key
  simp only [min_def,max_def]
  unfold Gap
  split_ifs <;> omega

theorem avoid_one_split {P : Drawing} {k : ℕ} (hP : Polygon n P k) (e : Key n) :
    ∃ w : Switch, e ∉ imageAt n w P := by
  refine ⟨avoid e,fun he => ?_⟩
  obtain ⟨⟨⟨a,b⟩,hab,eq⟩,hne⟩ := mem_imageAt.mp he
  obtain ⟨cap,hcap,hreg⟩ := hP
  obtain ⟨_,lt,le,h⟩ := (segment_bounds hreg).2 _ hab
  have odd := endpoints (avoid e) hcap lt le h (eq.symm ▸ hne)
  have upper : cap < 2*n := by unfold FullRange at hcap; omega
  obtain ⟨l,r⟩ := one_of_two eq
  rcases odd with ha|hb
  · exact (not_or.mpr (skip e hne a (lt.trans (le.trans_lt upper)) ha)) l
  exact (not_or.mpr (skip e hne b (le.trans_lt upper) hb)) r

end QuartetBlobProof
