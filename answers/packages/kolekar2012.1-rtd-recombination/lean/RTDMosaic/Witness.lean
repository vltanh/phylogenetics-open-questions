module

public import RTDMosaic.Fibre

@[expose] public section

namespace RTDMosaic

theorem family_splits (K : ℕ) :
    familyP K = prefixP K ++ suffixP K ∧
    familyQ K = prefixQ K ++ suffixQ K ∧
    familyR K = prefixP K ++ suffixQ K := by
  simp [familyP, familyQ, familyR, prefixP, prefixQ, suffixP, suffixQ,
    pRuns, qRuns, rRuns, train, List.append_assoc]

/-- `thm:mosaic` The common length and prefix lengths put the cut at the same position in both parents. -/
theorem family_lengths (K : ℕ) :
    (familyP K).length=13*K+2 ∧ (familyQ K).length=13*K+2 ∧
    (familyR K).length=13*K+2 ∧ (prefixP K).length=7*K+1 ∧
    (prefixQ K).length=7*K+1 := by
  simp [familyP, familyQ, familyR, prefixP, prefixQ, pRuns, qRuns, rRuns, train]
  omega

/-- `thm:mosaic` The mosaic is the literal splice. -/
theorem family_single_crossover (K : ℕ) :
    familyR K = (familyP K).take (7*K+1) ++ (familyQ K).drop (7*K+1) := by
  obtain ⟨hp,hq,hr⟩ := family_splits K
  obtain ⟨_,_,_,hlp,hlq⟩ := family_lengths K
  rw [hp,hq,hr,←hlp,List.take_append_length,hlp,←hlq,List.drop_append_length]

theorem family_p_difference (K : ℕ) (hK : 1 ≤ K) :
    window (familyP K) (8*K+1) 1 = [Base.C] ∧
    window (familyR K) (8*K+1) 1 = [Base.A] := by
  have remove_three (tail : List ℕ) :
      window (train K (K::K::(K+1)::tail)) (8*K+1) 1 =
        window (train K tail) (2*K) 1 := by
    rw [window_skip_head K K (8*K+1) 1 _ hK hK (by omega)]
    rw [show 8*K+1-(K+K)=6*K+1 by omega]
    rw [window_skip_head K K (6*K+1) 1 _ hK hK (by omega)]
    rw [show 6*K+1-(K+K)=4*K+1 by omega]
    rw [window_skip_head K (K+1) (4*K+1) 1 _ hK (by omega) (by omega)]
    rw [show 4*K+1-(K+(K+1))=2*K by omega]
  constructor
  · change window (train K [K,K,K+1,K,K+1,K]) (8*K+1) 1 = _
    rw [remove_three, window_skip_head K K (2*K) 1 _ hK hK (by omega)]
    rw [show 2*K-(K+K)=0 by omega, window_prefix_C K 1 _ hK]
    rfl
  · change window (train K [K,K,K+1,K+1,K,K]) (8*K+1) 1 = _
    rw [remove_three, window_inside_a K (K+1) (2*K) 1 _ hK (by omega)
      (by omega) (by omega)]
    rfl

theorem family_q_difference (K : ℕ) (hK : 1 ≤ K) :
    window (familyQ K) (4*K) 1 = [Base.A] ∧
    window (familyR K) (4*K) 1 = [Base.C] := by
  constructor
  · change window (train K [K,K+1,K,K+1,K,K]) (4*K) 1 = _
    rw [window_skip_head K K (4*K) 1 _ hK hK (by omega)]
    rw [show 4*K-(K+K)=2*K by omega]
    rw [window_inside_a K (K+1) (2*K) 1 _ hK (by omega) (by omega) (by omega)]
    rfl
  · change window (train K [K,K,K+1,K+1,K,K]) (4*K) 1 = _
    rw [window_skip_head K K (4*K) 1 _ hK hK (by omega)]
    rw [show 4*K-(K+K)=2*K by omega]
    rw [window_skip_head K K (2*K) 1 _ hK hK (by omega)]
    rw [show 2*K-(K+K)=0 by omega, window_prefix_C K 1 _ hK]
    rfl

/-- `thm:mosaic` The mosaic differs from both parents. -/
theorem family_novel (K : ℕ) (hK : 1 ≤ K) :
    familyR K ≠ familyP K ∧ familyR K ≠ familyQ K := by
  constructor
  · intro h
    have hx := congrArg (fun s => window s (8*K+1) 1) h
    rw [(family_p_difference K hK).1, (family_p_difference K hK).2] at hx
    cases hx
  · intro h
    have hx := congrArg (fun s => window s (4*K) 1) h
    rw [(family_q_difference K hK).1, (family_q_difference K hK).2] at hx
    cases hx

/-- `thm:mosaic` All indexed short profiles coincide. -/
theorem family_profiles (K : ℕ) :
    observe K (familyP K) = observe K (familyR K) ∧
    observe K (familyQ K) = observe K (familyR K) := by
  have h := arbitrary_bound_mosaic_profiles K K K (K+1) le_rfl le_rfl (by omega)
  exact ⟨short_equal_observe K _ _ h.1, short_equal_observe K _ _ h.2⟩

/-- `cor:impossible` Known parents do not distinguish the pure and mosaic queries. -/
theorem no_raw_parent_classifier (K : ℕ)
    (f : DNA → DNA → Observation K → Bool) :
    ¬(f (familyP K) (familyQ K) (observe K (familyP K)) = false ∧
      f (familyP K) (familyQ K) (observe K (familyR K)) = true) := by
  intro h
  rw [(family_profiles K).1] at h
  have hf : (false : Bool) = true := h.1.symm.trans h.2
  cases hf

/-- `cor:impossible` The sum of the error probabilities is one. -/
theorem family_randomized_error_sum (K : ℕ)
    (p : DNA → DNA → Observation K → ℝ) :
    p (familyP K) (familyQ K) (observe K (familyP K)) +
      (1-p (familyP K) (familyQ K) (observe K (familyR K))) = 1 := by
  rw [(family_profiles K).1]
  ring

/-- `cor:impossible` The worst error is at least one half. -/
theorem family_worst_error (K : ℕ)
    (p : DNA → DNA → Observation K → ℝ) :
    (1/2 : ℝ) ≤ max (p (familyP K) (familyQ K) (observe K (familyP K)))
      (1-p (familyP K) (familyQ K) (observe K (familyR K))) := by
  have h := family_randomized_error_sum K p
  have h₁ := le_max_left (p (familyP K) (familyQ K) (observe K (familyP K)))
    (1-p (familyP K) (familyQ K) (observe K (familyR K)))
  have h₂ := le_max_right (p (familyP K) (familyQ K) (observe K (familyP K)))
    (1-p (familyP K) (familyQ K) (observe K (familyR K)))
  linarith

end RTDMosaic
