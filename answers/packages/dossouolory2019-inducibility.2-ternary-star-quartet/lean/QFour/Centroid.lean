import QFour.Branches

namespace QFour

theorem Recenter.total {C D : Centre} (h : Recenter C D) : total C=total D := by
  cases h <;> simp [QFour.total,branches,leaves] <;> omega

theorem Recenter.value {C D : Centre} (h : Recenter C D) : value C=value D := by
  cases h <;> simp [QFour.value,QFour.total,branches,contribution,leaves,copies,stars,Nat.cast_add] <;> ring

theorem reachable_total {C D : Centre} (h : Reachable C D) : total C=total D := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.total

theorem reachable_value {C D : Centre} (h : Reachable C D) : value C=value D := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.value

theorem total_pos (C : Centre) : 0<total C := by
  cases C with
  | two a b => simp only [total,branches,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil]; have := leaves_pos a; omega
  | three a b c => simp only [total,branches,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil]; have := leaves_pos a; omega
  | four a b c d => simp only [total,branches,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil]; have := leaves_pos a; omega

private def CanImprove (C : Centre) : Prop :=
  ∃ D, Reachable C D ∧ largest D<largest C

private theorem rotate2_transfer (a b : Tree)
    (h : CanImprove (.two b a)) : CanImprove (.two a b) := by
  obtain ⟨D,hr,hm⟩ := h
  refine ⟨D,(Relation.ReflTransGen.single (Recenter.rotate2 a b)).trans hr,?_⟩
  simpa [largest,max_comm,max_left_comm,max_assoc] using hm

private theorem rotate3_transfer (a b c : Tree)
    (h : CanImprove (.three b c a)) : CanImprove (.three a b c) := by
  obtain ⟨D,hr,hm⟩ := h
  refine ⟨D,(Relation.ReflTransGen.single (Recenter.rotate3 a b c)).trans hr,?_⟩
  simpa [largest,max_comm,max_left_comm,max_assoc] using hm

private theorem rotate4_transfer (a b c d : Tree)
    (h : CanImprove (.four b c d a)) : CanImprove (.four a b c d) := by
  obtain ⟨D,hr,hm⟩ := h
  refine ⟨D,(Relation.ReflTransGen.single (Recenter.rotate4 a b c d)).trans hr,?_⟩
  simpa [largest,max_comm,max_left_comm,max_assoc] using hm

private theorem move2 (a b : Tree) (h : total (.two a b)<2*leaves a) :
    CanImprove (.two a b) := by
  cases a with
  | leaf =>
    simp [total] at h
    have hb := leaves_pos b
    omega
  | fork a₁ a₂ =>
    refine ⟨.three a₁ a₂ b,Relation.ReflTransGen.single (Recenter.twoFork a₁ a₂ b),?_⟩
    have h1 := leaves_pos a₁
    have h2 := leaves_pos a₂
    simp [total] at h
    simp [largest]
    omega
  | triple a₁ a₂ a₃ =>
    refine ⟨.four a₁ a₂ a₃ b,
      Relation.ReflTransGen.single (Recenter.twoTriple a₁ a₂ a₃ b),?_⟩
    have h1 := leaves_pos a₁
    have h2 := leaves_pos a₂
    have h3 := leaves_pos a₃
    simp [total] at h
    simp [largest]
    omega

private theorem move3 (a b c : Tree) (h : total (.three a b c)<2*leaves a) :
    CanImprove (.three a b c) := by
  cases a with
  | leaf =>
    simp [total] at h
    have hb := leaves_pos b
    have hc := leaves_pos c
    omega
  | fork a₁ a₂ =>
    refine ⟨.three a₁ a₂ (.fork b c),
      Relation.ReflTransGen.single (Recenter.threeFork a₁ a₂ b c),?_⟩
    have h1 := leaves_pos a₁
    have h2 := leaves_pos a₂
    simp [total] at h
    simp [largest]
    omega
  | triple a₁ a₂ a₃ =>
    refine ⟨.four a₁ a₂ a₃ (.fork b c),
      Relation.ReflTransGen.single (Recenter.threeTriple a₁ a₂ a₃ b c),?_⟩
    have h1 := leaves_pos a₁
    have h2 := leaves_pos a₂
    have h3 := leaves_pos a₃
    simp [total] at h
    simp [largest]
    omega

private theorem move4 (a b c d : Tree) (h : total (.four a b c d)<2*leaves a) :
    CanImprove (.four a b c d) := by
  cases a with
  | leaf =>
    simp [total] at h
    have hb := leaves_pos b
    have hc := leaves_pos c
    have hd := leaves_pos d
    omega
  | fork a₁ a₂ =>
    refine ⟨.three a₁ a₂ (.triple b c d),
      Relation.ReflTransGen.single (Recenter.fourFork a₁ a₂ b c d),?_⟩
    have h1 := leaves_pos a₁
    have h2 := leaves_pos a₂
    simp [total] at h
    simp [largest]
    omega
  | triple a₁ a₂ a₃ =>
    refine ⟨.four a₁ a₂ a₃ (.triple b c d),
      Relation.ReflTransGen.single (Recenter.fourTriple a₁ a₂ a₃ b c d),?_⟩
    have h1 := leaves_pos a₁
    have h2 := leaves_pos a₂
    have h3 := leaves_pos a₃
    simp [total] at h
    simp [largest]
    omega

private theorem improve (C : Centre) (hn : ¬balanced C) : CanImprove C := by
  unfold balanced at hn
  push_neg at hn
  obtain ⟨t,ht,hh⟩ := hn
  cases C with
  | two a b =>
    simp only [branches,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with hfirst | hlast
    · subst t
      exact move2 a b hh
    · subst t
      apply rotate2_transfer
      exact move2 b a (by simpa [total,Nat.add_comm] using hh)
  | three a b c =>
    simp only [branches,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with hfirst | hsecond | hlast
    · subst t
      exact move3 a b c hh
    · subst t
      apply rotate3_transfer
      exact move3 b c a (by simpa [total,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hh)
    · subst t
      apply rotate3_transfer
      apply rotate3_transfer
      exact move3 c a b (by simpa [total,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hh)
  | four a b c d =>
    simp only [branches,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with hfirst | hsecond | hthird | hlast
    · subst t
      exact move4 a b c d hh
    · subst t
      apply rotate4_transfer
      exact move4 b c d a (by simpa [total,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hh)
    · subst t
      apply rotate4_transfer
      apply rotate4_transfer
      exact move4 c d a b (by simpa [total,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hh)
    · subst t
      apply rotate4_transfer
      apply rotate4_transfer
      apply rotate4_transfer
      exact move4 d a b c (by simpa [total,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hh)

/-- Constructive centroid descent on actual branch trees. Its termination
measure is the largest branch leaf count; existence is not a hypothesis. -/
theorem centroid (C : Centre) : ∃ D, Reachable C D ∧ balanced D := by
  have aux : ∀ m : ℕ, ∀ C : Centre, largest C=m →
      ∃ D, Reachable C D ∧ balanced D := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro C hm
      by_cases hb : balanced C
      · exact ⟨C,Relation.ReflTransGen.refl,hb⟩
      · obtain ⟨D,hr,hd⟩ := improve C hb
        obtain ⟨E,he,hbal⟩ := ih (largest D) (by omega) D rfl
        exact ⟨E,hr.trans he,hbal⟩
  exact aux (largest C) C rfl

theorem initial_total {T : Tree} {C : Centre} (h : initial T=some C) :
    total C=leaves T := by
  cases T with
  | leaf => simp at h
  | fork a b => simp only [initial,Option.some.injEq] at h; subst C; simp [total]
  | triple a b c => simp only [initial,Option.some.injEq] at h; subst C; simp [total,Nat.add_assoc]

theorem initial_value {T : Tree} {C : Centre} (h : initial T=some C) :
    value C=copies T := by
  cases T with
  | leaf => simp at h
  | fork a b =>
    simp only [initial,Option.some.injEq] at h
    subst C
    simp [value,total,contribution,Nat.cast_add]
    ring
  | triple a b c =>
    simp only [initial,Option.some.injEq] at h
    subst C
    simp [value,total,contribution,Nat.cast_add]
    ring

end QFour

