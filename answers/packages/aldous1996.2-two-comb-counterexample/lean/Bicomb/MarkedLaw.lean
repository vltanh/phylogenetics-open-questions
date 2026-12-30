module

public import Bicomb.MarkedBlock

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

private theorem block_ratio {n k r : ℕ} (h : k ≤ n) (hr : r = n - k) (b m : ℝ) :
    (b * k.factorial * m) / (n.factorial : ℝ) =
      (b / (n.choose k : ℝ)) * (m / (r.factorial : ℝ)) := by
  subst r
  have hp : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← Nat.choose_mul_factorial_mul_factorial h, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
  rw [mul_right_comm b, mul_right_comm (n.choose k : ℝ), mul_div_mul_right _ _ hp]

/-- The clade event factors against every event of the entire survivor order. -/
theorem marked_survivor {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x)
    (q : Word → Prop) [DecidablePred q] :
    uniformMass (histories x) (fun w => c ∈ tree w ∧ q (eraseTo w (x \ c))) =
      2 / ((x.card + 1).choose c.card : ℝ) * uniformMass (histories (x \ c)) q := by
  rw [uniformMass_cards (histories_nodup x), uniformMass_cards (histories_nodup (x \ c)),
    marked_block_count hc hp, histories_length, histories_length, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_ofNat]
  have h := Finset.card_lt_card hp
  apply block_ratio (by omega)
  rw [Finset.card_sdiff_of_subset hp.1]
  omega

theorem comb_survivor {x c : Labels} (hc : 2 ≤ c.card) (hsub : c ⊆ x)
    (q : List ℕ → Prop) [DecidablePred q] :
    uniformMass (orders x) (fun l => c ∈ comb l ∧ q (l.filter fun i => decide (i ∈ x \ c))) =
      1 / (x.card.choose c.card : ℝ) * uniformMass (orders (x \ c)) q := by
  rw [uniformMass_cards (orders_nodup x), uniformMass_cards (orders_nodup (x \ c)),
    comb_block_count hc hsub, orders_length, orders_length, Nat.cast_mul]
  simpa only [one_mul] using block_ratio (Finset.card_le_card hsub)
    (Finset.card_sdiff_of_subset hsub) 1 ((((orders (x \ c)).toFinset.filter q).card) : ℝ)

/-- The joint mass for any event on the survivor tree. -/
theorem marked_joint_mass {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x)
    (q : Hierarchy → Prop) [DecidablePred q] :
    mass markedLaw x (fun h => c ∈ h ∧ q (restrictTree h (x \ c))) =
      2 / ((x.card + 1).choose c.card : ℝ) * mass markedLaw (x \ c) q := by
  have hs := Finset.sdiff_nonempty.mpr hp.2
  rw [marked_mass (hs.mono Finset.sdiff_subset), marked_mass hs]
  refine Eq.trans ?_ (marked_survivor hc hp (fun w => q (tree w)))
  exact uniformMass_congr fun _ hw => by rw [history_restrict hw hs Finset.sdiff_subset]

theorem comb_joint_mass {x c : Labels} (hc : 2 ≤ c.card) (hp : c ⊂ x)
    (q : Hierarchy → Prop) [DecidablePred q] :
    mass combLaw x (fun h => c ∈ h ∧ q (restrictTree h (x \ c))) =
      1 / (x.card.choose c.card : ℝ) * mass combLaw (x \ c) q := by
  have hs := Finset.sdiff_nonempty.mpr hp.2
  rw [comb_mass (hs.mono Finset.sdiff_subset), comb_mass hs]
  refine Eq.trans ?_ (comb_survivor hc hp.1 (fun l => q (comb l)))
  exact uniformMass_congr fun _ _ => by rw [restrict_comb]

theorem marked_clade_mass (x c : Labels) (hc : 2 ≤ c.card) (hp : c ⊂ x) :
    mass markedLaw x (fun h => c ∈ h) = 2 / ((x.card + 1).choose c.card : ℝ) := by
  simpa [(marked_probability _ (Finset.sdiff_nonempty.mpr hp.2)).2.2] using
    marked_joint_mass hc hp (fun _ => True)

theorem comb_clade_mass (x c : Labels) (hc : 2 ≤ c.card) (hp : c ⊂ x) :
    mass combLaw x (fun h => c ∈ h) = 1 / (x.card.choose c.card : ℝ) := by
  simpa [(comb_probability _ (Finset.sdiff_nonempty.mpr hp.2)).2.2] using
    comb_joint_mass hc hp (fun _ => True)

theorem ProbabilityLaw.mass_at {p : Law} (hp : ProbabilityLaw p) {x : Labels}
    (hx : x.Nonempty) (t : Hierarchy) :
    mass p x (fun h => h = t) = p x t := by
  rw [mass, Finset.sum_eq_single t]
  · simp
  · intro h _ hne
    simp [hne]
  · intro ht
    simp [(hp x hx).2.1 t (fun hb => ht (binary_clusters hb))]

theorem ProbabilityLaw.mass_congr_binary {p : Law} (hp : ProbabilityLaw p) {x : Labels}
    (hx : x.Nonempty) {q r : Hierarchy → Prop} (he : ∀ h, Binary x h → (q h ↔ r h)) :
    mass p x q = mass p x r := by
  unfold mass
  apply Finset.sum_congr rfl
  intro h _
  by_cases hb : Binary x h
  · simp [he h hb]
  · simp [(hp x hx).2.1 h hb]

theorem ProbabilityLaw.singleton_elimination {p : Law} (hp : ProbabilityLaw p)
    (hs : SamplingConsistent p) {x c : Labels} (hc : c.card = 1) (hsub : c ⊂ x) :
    Eliminate p x c := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
  have hi := Finset.singleton_subset_iff.mp hsub.1
  have hx : x.Nonempty := ⟨i, hi⟩
  have hm : mass p x (fun h => ({i} : Labels) ∈ h) = 1 := by
    refine Eq.trans (hp.mass_congr_binary hx ?_) (hp x hx).2.2
    exact fun _ hb => iff_true_intro (binary_singleton hb hi)
  refine ⟨by rw [hm]; exact one_pos, ?_⟩
  intro t
  rw [hm, one_mul]
  refine Eq.trans (hp.mass_congr_binary hx ?_)
    (hs x _ (Finset.sdiff_nonempty.mpr hsub.2) Finset.sdiff_subset t)
  exact fun _ hb => and_iff_right (binary_singleton hb hi)

theorem marked_elimination : AllElimination markedLaw := by
  intro x c hc hp
  have hpos := Finset.card_pos.mpr hc
  by_cases h : c.card = 1
  · exact marked_probability.singleton_elimination marked_sampling h hp
  have hcard : 2 ≤ c.card := by omega
  have hpos := Nat.choose_pos (show c.card ≤ x.card + 1 from
    (Finset.card_le_card hp.1).trans (Nat.le_succ _))
  refine ⟨by rw [marked_clade_mass x c hcard hp]; positivity, fun t => ?_⟩
  rw [marked_clade_mass x c hcard hp, ← marked_probability.mass_at
    (Finset.sdiff_nonempty.mpr hp.2) t]
  exact marked_joint_mass hcard hp (fun h => h = t)

theorem comb_elimination : AllElimination combLaw := by
  intro x c hc hp
  have hpos := Finset.card_pos.mpr hc
  by_cases h : c.card = 1
  · exact comb_probability.singleton_elimination comb_sampling h hp
  have hcard : 2 ≤ c.card := by omega
  have hpos := Nat.choose_pos (Finset.card_le_card hp.1)
  refine ⟨by rw [comb_clade_mass x c hcard hp]; positivity, fun t => ?_⟩
  rw [comb_clade_mass x c hcard hp, ← comb_probability.mass_at
    (Finset.sdiff_nonempty.mpr hp.2) t]
  exact comb_joint_mass hcard hp (fun h => h = t)

end Bicomb
