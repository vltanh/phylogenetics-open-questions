module

public import QuartetBlob.Cyclic
public import QuartetBlob.Circle

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

lemma neighbors_cannot_cross {a b c d : Gap n} (near : Near a c)
    {e f : Key n} (p : nontrivial e) (q : nontrivial f)
    (h : separates e a b c d) (g : separates f a d c b) : False := by
  have := pred_cases a
  have := succ_cases a
  simp only [separates,halfOpenArc,ite_eq_left p.1.le,ite_eq_left q.1.le] at h g
  unfold Near at near
  unfold Gap at *
  omega

lemma included_right {a b c d : Gap n} {e : Key n} (near : d = predecessor a)
    (p : nontrivial e) (h : separates e a b c d) :
    e.1 = a ∨ e.2 = a := by
  subst d
  have := pred_cases a
  simp only [separates,halfOpenArc,ite_eq_left p.1.le] at h
  unfold Gap at *
  omega

lemma rank_bound (a x : Gap n) : between a x < n := by
  unfold between Gap
  split <;> omega

lemma rank_inj {a x y : Gap n} (p : between a x = between a y) : x = y := by
  unfold between at p
  unfold Gap at *
  split_ifs at p <;> omega

lemma rank_pos {a x : Gap n} : 0 < between a x ↔ x ≠ a := by
  unfold between Gap
  split <;> omega

lemma rank_pred {a x : Gap n} (p : 0 < between a x) :
    between a (predecessor x) + 1 = between a x := by
  have := pred_cases x
  unfold between Gap at *
  split_ifs at * <;> omega

lemma extremes {a c : Gap n} (ac : a ≠ c) (nn : ¬ Near a c) :
    between a (nextGap a) = 1 ∧ between a (predecessor a) + 1 = n ∧
    1 < between a c ∧ between a c + 1 < n := by
  have := pred_cases a
  have := succ_cases a
  unfold Near at nn
  unfold between Gap at *
  split_ifs <;> omega

lemma incident (a g : Gap n) (x : Gap n) :
    halfOpenArc a g x ↔ between a x < between a g := by
  unfold halfOpenArc between Gap at *
  split_ifs <;> omega

lemma exchange_key {a g : Gap n} (h : a ≠ g) (x y z w : Gap n) :
    separates (key a g) x y z w ↔ separates (a,g) x y z w := by
  rcases lt_or_gt_of_ne h with l|l
  · simp [key,min_eq_left l.le,max_eq_right l.le]
  simp only [key,min_eq_right l.le,max_eq_left l.le,separates,halfOpenArc,
    ite_eq_right l.not_ge, ite_eq_left l.le]
  unfold Gap at *
  omega

lemma key_get {e : Key n} (p : nontrivial e) {a : Gap n} (ha : e.1 = a ∨ e.2 = a) :
    ∃ g : Gap n, g ≠ a ∧ e = key a g := by
  rcases ha with rfl|rfl
  · exact ⟨e.2,p.1.ne',by simp [key,min_eq_left p.1.le,max_eq_right p.1.le]⟩
  exact ⟨e.1,p.1.ne,by simp [key,min_eq_right p.1.le,max_eq_left p.1.le]⟩

lemma left_hit {a b c : Gap n} {e : Key n} (hn : between a (predecessor a) + 1 = n)
    (p : nontrivial e) (u : separates e a b c (predecessor a)) :
    ∃ g, e = key a g ∧ between a b < between a g ∧ between a g ≤ between a c := by
  obtain ⟨g,hg,rfl⟩ := key_get p (included_right rfl p u)
  rw [exchange_key hg.symm] at u
  simp only [separates,incident] at u
  have := rank_pos.mpr hg
  have := rank_bound a g
  have : between a a = 0 := by simp [between]
  exact ⟨g,rfl,by omega,by omega⟩

lemma left_make {a b c g : Gap n} (hn : between a (predecessor a) + 1 = n)
    (h : between a b < between a g) (i : between a g ≤ between a c) :
    separates (key a g) a b c (predecessor a) := by
  have hg := rank_pos.mp (show 0 < between a g by omega)
  rw [exchange_key hg.symm]
  simp only [separates,incident]
  have := rank_bound a g
  have : between a a = 0 := by simp [between]
  exact Or.inl ⟨by omega,h,by omega,by omega⟩

lemma right_hit {a c d : Gap n} {e : Key n} (da : d ≠ a) (hc : 1 < between a c)
    (p : nontrivial e) (u : separates e a d c (nextGap a)) :
    ∃ g, e = key (nextGap a) g ∧ between a c < between a g ∧ between a g ≤ between a d := by
  have hs := succ_cases a
  have h : e.1 = nextGap a ∨ e.2 = nextGap a := by
    simp only [separates,halfOpenArc,ite_eq_left p.1.le] at u
    unfold Gap at *
    omega
  obtain ⟨g,hg,rfl⟩ := key_get p h
  have ag : a ≠ g := by
    simp only [nontrivial,key,min_def,max_def] at p
    unfold Gap at *
    split_ifs at p <;> omega
  rw [exchange_key hg.symm] at u
  simp only [separates,halfOpenArc] at u
  refine ⟨g,rfl,?_⟩
  unfold between at *
  unfold Gap at *
  split_ifs at * <;> omega

lemma right_make {a c d g : Gap n} (hc : 1 < between a c)
    (h : between a c < between a g) (i : between a g ≤ between a d) :
    separates (key (nextGap a) g) a d c (nextGap a) := by
  have hs := succ_cases a
  have ng : nextGap a ≠ g := by
    unfold between at h hc
    unfold Gap at *
    split_ifs at * <;> omega
  rw [exchange_key ng]
  unfold separates
  simp only [halfOpenArc]
  unfold between at *
  unfold Gap at *
  split_ifs at * <;> omega

end QuartetBlobProof
