module

public import TransversalRooting.Addresses

@[expose] public section

namespace TransversalRooting


private lemma balanced_direction (S : Finset Address) (hs : 1 < S.card) :
    ∃ p : Address, (∃ e ∈ S, p <+: e ∧ p ≠ e) ∧
      ∀ o : Option Bool, (S.filter fun e => direction p e = o).card ≤ (S.card+1)/2 := by
  let size := fun p : Address => (S.filter fun e => p <+: e).card
  let n := (S.card+1)/2
  let A := (S.biUnion fun e => e.inits.toFinset).filter fun p => n < size p
  have ha (p : Address) : p ∈ A ↔ n < size p := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, ?_⟩
    intro h
    obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.zero_le n |>.trans_lt h)
    obtain ⟨hs', hp⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨e, hs', List.mem_toFinset.mpr
      ((List.mem_inits p e).mpr hp)⟩, h⟩
  have hn : 1 ≤ n ∧ n < S.card := by unfold n; omega
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image A List.length
    ⟨[], (ha []).mpr (by simpa [size] using hn.2)⟩
  have hv := (ha p).mp hp
  refine ⟨p, ?_, ?_⟩
  · by_contra! h
    have hsub : (S.filter fun e => p <+: e) ⊆ {p} := by
      intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_singleton.mpr (h x h1 h2).symm
    have hc : size p ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  intro o
  cases o with
  | none =>
    have hsub : (S.filter fun e => direction p e = none) ⊆
        insert p (S.filter fun e => ¬ p <+: e) := by
      intro e he
      obtain ⟨hs', hd⟩ := Finset.mem_filter.mp he
      by_cases heq : p = e
      · exact Finset.mem_insert.mpr (Or.inl heq.symm)
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs', ?_⟩)
      intro h
      obtain ⟨b, hx⟩ := direction_proper p e h heq
      simp [hd] at hx
    apply (Finset.card_le_card hsub).trans
    apply (Finset.card_insert_le _ _).trans
    have := Finset.card_filter_add_card_filter_not (s := S) (fun e => p <+: e)
    change size p + (S.filter fun e => ¬ p <+: e).card = S.card at this
    change (S.filter fun e => ¬ p <+: e).card + 1 ≤ n
    omega
  | some b =>
    have hl : size (p ++ [b]) ≤ n := by
      by_contra! h
      have hh := hmax _ ((ha _).mpr h)
      simp at hh
    simpa only [size, ← direction_child] using hl

/-- A single pair of terminal probes contracts every active edge set by a rounded half. -/
theorem centroid_probes {L : Type*} (path : L → Address) (h : Branching path)
    (S : Finset Address) (hs : 1 < S.card) (hv : ∀ e ∈ S, ∃ x, e <+: path x) :
    ∃ (p : Address) (x y : L), ∀ e ∈ S, ∀ d : Address → ℝ, IncreasingTo e d →
      let o := probe (attenuation (d (sharedPath e (path x))))
        (attenuation (d (sharedPath e (path y))))
      e ∈ (S.filter fun v => direction p v = o) ∧
        (S.filter fun v => direction p v = o).card ≤ (S.card+1)/2 := by
  obtain ⟨p, ⟨e, he, hp, hne⟩, hbalance⟩ := balanced_direction S hs
  obtain ⟨z, hz⟩ := hv e he
  have hneq : p ≠ path z := fun h' => hne (hp.eq_of_length_le (h' ▸ hz.length_le))
  obtain ⟨x, hx⟩ := h p z (hp.trans hz) hneq false
  obtain ⟨y, hy⟩ := h p z (hp.trans hz) hneq true
  refine ⟨p, x, y, ?_⟩
  intro v hv' d hd o
  have hd' : o = direction p v := direction_from_probes v p _ _ hx hy d hd
  exact ⟨Finset.mem_filter.mpr ⟨hv', hd'.symm⟩, hbalance o⟩

/-- A directional search that works for arbitrary active edge sets.
Its queries are valid forks and the replies outside such forks are irrelevant. -/
theorem network_plan (allowed : Address → Prop) (S : Finset Address) (q : ℕ)
    (hsize : S.card ≤ 2^q)
    (hv : ∀ p, (∃ e ∈ S, p <+: e ∧ p ≠ e) → allowed p) :
    ∃ plan : RootPlan allowed q, ∀ e ∈ S, ∀ ask : Address → Option Bool,
      (∀ p, allowed p → ask p = direction p e) → plan.run ask = e := by
  have small (k : ℕ) (A : Finset Address) (h : A.card ≤ 1) :
      ∃ plan : RootPlan allowed k, ∀ e ∈ A, ∀ ask : Address → Option Bool,
        (∀ p, allowed p → ask p = direction p e) → plan.run ask = e := by
    by_cases hne : A.Nonempty
    · obtain ⟨x, hx⟩ := hne
      refine ⟨.leaf x, fun e he _ _ => ?_⟩
      exact (Finset.card_le_one.mp h) x hx e he
    exact ⟨.leaf [], fun e he => (hne ⟨e,he⟩).elim⟩
  induction q generalizing S with
  | zero => exact small 0 S (by simpa using hsize)
  | succ q ih =>
    by_cases h : 1 < S.card
    · obtain ⟨p, hp, hb⟩ := balanced_direction S h
      have hvalid := hv p hp
      let A := fun i => S.filter (fun v => direction p v = i)
      have hs (i : Option Bool) : (A i).card ≤ 2^q := by
        rw [pow_succ] at hsize
        apply (hb i).trans
        omega
      have hsub (i : Option Bool) (u : Address) (hu : ∃ e ∈ A i, u <+: e ∧ u ≠ e) :
          allowed u := by
        obtain ⟨e,he,hw⟩ := hu
        exact hv u ⟨e,(Finset.mem_filter.mp he).1,hw⟩
      choose plans hplans using fun i => ih (A i) (hs i) (hsub i)
      refine ⟨.fork p hvalid plans, fun e he ask ha => ?_⟩
      exact hplans (ask p) e (Finset.mem_filter.mpr ⟨he,(ha p hvalid).symm⟩) ask ha
    exact small (q+1) S (by omega)

/-- A binary search tree with two added leaves per top cycle has linear size in the taxa. -/
theorem network_budget (n c l : ℕ) (leaves : l ≤ n+c) (ports : 4*c+2 ≤ l)
    (S : Finset Address) (edges : S.card + 3 = 2*l)
    (allowed : Address → Prop)
    (hv : ∀ p, (∃ e ∈ S, p <+: e ∧ p ≠ e) → allowed p) :
    3*c+2 ≤ n ∧ S.card ≤ 2*n + 2*((n-2)/3) - 3 ∧
      ∃ plan : RootPlan allowed (Nat.clog 2 S.card), ∀ e ∈ S, ∀ ask : Address → Option Bool,
        (∀ p, allowed p → ask p = direction p e) → plan.run ask = e := by
  refine ⟨by omega, by omega, ?_⟩
  exact network_plan allowed S _ (Nat.le_pow_clog (by decide : 1 < 2) S.card) hv

end TransversalRooting
