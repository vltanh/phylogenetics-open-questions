module

public import IndexSpectra.Defs
public import IndexSpectra.Bits

@[expose] public section

namespace IndexSpectra
theorem shape_refl (t : Tree) : ShapeEq t t := by
  induction t with
  | leaf => trivial
  | fork a b ha hb => exact Or.inl ⟨ha,hb⟩

theorem shape_leaves {a b : Tree} (h : ShapeEq a b) : leaves a = leaves b := by
  induction a generalizing b with
  | leaf => cases b <;> simp_all [ShapeEq,leaves]
  | fork a c ha hc =>
    cases b with
    | leaf => exact False.elim h
    | fork b d =>
      rcases h with ⟨ab,cd⟩|⟨ad,cb⟩
      · simp [leaves,ha ab,hc cd]
      · simp [leaves,ha ad,hc cb,Nat.add_comm]

theorem leaves_pos (t : Tree) : 0 < leaves t := by
  induction t <;> simp_all [leaves]; omega

theorem one_leaf {t : Tree} (h : leaves t = 1) : t = .leaf := by
  cases t with
  | leaf => rfl
  | fork a b =>
    have := leaves_pos a
    have := leaves_pos b
    simp only [leaves] at h
    omega

theorem rogers_le_symmetry (t : Tree) : rogers t ≤ symmetry t := by
  classical
  induction t with
  | leaf => simp [rogers,symmetry]
  | fork a b ha hb =>
    simp only [rogers,symmetry]
    by_cases h : ShapeEq a b
    · simp only [ite_eq_left h,ite_eq_left (shape_leaves h)]; omega
    · simp only [ite_eq_right h]
      split <;> omega

theorem weight_rogers (t : Tree) : weight (leaves t) ≤ rogers t + 1 := by
  induction t with
  | leaf => simp [leaves,rogers]
  | fork a b ha hb =>
    simp only [leaves,rogers]
    by_cases h : leaves a=leaves b
    · rw [ite_eq_left h,←h,show leaves a+leaves a=2*leaves a by omega,weight_even]
      omega
    · rw [ite_eq_right h]
      have := weight_add_le (leaves a) (leaves b)
      omega

theorem zero_power (t : Tree) (hz : rogers t=0) : ∃ h : Nat, leaves t=2^h := by
  induction t with
  | leaf => exact ⟨0,rfl⟩
  | fork a b ha hb =>
    simp only [rogers] at hz
    split at hz
    · rename_i e
      have za : rogers a=0 := by omega
      obtain ⟨k,hk⟩ := ha za
      refine ⟨k+1,?_⟩
      simp only [leaves,Nat.pow_succ]
      omega
    · omega

theorem zeros_same_shape (a b : Tree) (ha : rogers a=0) (hb : rogers b=0)
    (hn : leaves a=leaves b) : ShapeEq a b := by
  induction a generalizing b with
  | leaf =>
    have : b=.leaf := one_leaf hn.symm
    subst b
    trivial
  | fork a c ia ic =>
    cases b with
    | leaf =>
      have := leaves_pos a; have := leaves_pos c
      simp only [leaves] at hn
      omega
    | fork b d =>
      simp only [rogers] at ha hb
      split at ha <;> try omega
      split at hb <;> try omega
      rename_i e1 e2
      simp only [leaves] at hn
      exact Or.inl ⟨ia b (by omega) (by omega) (by omega),
        ic d (by omega) (by omega) (by omega)⟩

theorem zero_symmetry (t : Tree) (hz : rogers t=0) : symmetry t=0 := by
  classical
  induction t with
  | leaf => rfl
  | fork a b ha hb =>
    simp only [rogers] at hz
    split at hz <;> try omega
    rename_i e
    have za : rogers a=0 := by omega
    have zb : rogers b=0 := by omega
    simp [symmetry,ha za,hb zb,zeros_same_shape a b za zb e]

theorem one_weight_two (t : Tree) (ho : rogers t=1) : weight (leaves t)=2 := by
  induction t with
  | leaf => simp [rogers] at ho
  | fork a b ha hb =>
    simp only [rogers] at ho
    by_cases h : leaves a=leaves b
    · rw [ite_eq_left h] at ho
      have hs : leaves (.fork a b)=2*leaves a := by simp [leaves]; omega
      rw [hs,weight_even]
      by_cases one : rogers a=1
      · exact ha one
      · have oneb : rogers b=1 := by omega
        rw [h]; exact hb oneb
    · rw [ite_eq_right h] at ho
      obtain ⟨i,hi⟩ := zero_power a (by omega)
      obtain ⟨j,hj⟩ := zero_power b (by omega)
      have ne : i≠j := by intro e; apply h; rw [hi,hj,e]
      simpa [leaves,hi,hj] using weight_two_powers i j ne

theorem one_symmetry_weight_two (t : Tree) (ho : symmetry t=1) : weight (leaves t)=2 := by
  have le := rogers_le_symmetry t
  have ne : rogers t≠0 := by
    intro hz
    have := zero_symmetry t hz
    omega
  exact one_weight_two t (by omega)

theorem symmetry_upper (t : Tree) : symmetry t ≤ leaves t - 2 := by
  classical
  induction t with
  | leaf => simp [symmetry,leaves]
  | fork a b ha hb =>
    have pa := leaves_pos a
    have pb := leaves_pos b
    by_cases ea : a=.leaf
    · subst a
      by_cases eb : b=.leaf
      · subst b; simp [symmetry,leaves,ShapeEq]
      · have nb : 2≤leaves b := by
          have ne : leaves b≠1 := fun h => eb (one_leaf h)
          omega
        simp only [symmetry,leaves] at *
        split <;> omega
    · have na : 2≤leaves a := by
        have ne : leaves a≠1 := fun h => ea (one_leaf h)
        omega
      by_cases eb : b=.leaf
      · subst b
        simp only [symmetry,leaves] at *
        split <;> omega
      · have nb : 2≤leaves b := by
          have ne : leaves b≠1 := fun h => eb (one_leaf h)
          omega
        simp only [symmetry,leaves]
        split <;> omega

theorem rogers_admissible (t : Tree) : Admissible (leaves t) (rogers t) := by
  by_cases h : leaves t=1
  · have e := one_leaf h
    subst t
    exact Or.inl ⟨rfl,rfl⟩
  · have p := leaves_pos t
    have w := weight_rogers t
    have u := Nat.le_trans (rogers_le_symmetry t) (symmetry_upper t)
    refine Or.inr ⟨by omega,w,by omega,?_⟩
    intro one
    rw [one_weight_two t one]
    decide

theorem symmetry_admissible (t : Tree) : Admissible (leaves t) (symmetry t) := by
  by_cases h : leaves t=1
  · have e := one_leaf h
    subst t
    exact Or.inl ⟨rfl,rfl⟩
  · have p := leaves_pos t
    have w := weight_rogers t
    have j := rogers_le_symmetry t
    have u := symmetry_upper t
    refine Or.inr ⟨by omega,by omega,by omega,?_⟩
    intro one
    rw [one_symmetry_weight_two t one]
    decide

theorem symmetry_lt_leaves (t : Tree) : symmetry t < leaves t := by
  have hp := leaves_pos t
  have hu := symmetry_upper t
  omega

theorem rogers_lt_leaves (t : Tree) : rogers t < leaves t := by
  have hl := rogers_le_symmetry t
  have hu := symmetry_lt_leaves t
  omega

end IndexSpectra
