module

public import SwitchingPruning.Embedding

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

theorem transit_comparison {V : Type*} (c d : V → V → ℕ) (h : ∀ u v, c u v ≤ d u v)
    (a : V) (xs : List V) :
    transit c a xs ≤ transit d a xs ∧
    (transit c a xs = transit d a xs ↔ ∀ u v, (u, v) ∈ Pairs a xs → c u v = d u v) := by
  induction xs generalizing a with
  | nil => simp [transit, Pairs]
  | cons b xs ih =>
    obtain ⟨hle, he⟩ := ih b
    have := h a b
    simp only [transit, Pairs, List.mem_cons, Prod.mk.injEq]
    refine ⟨by omega, ?_⟩
    constructor
    · intro heq u v hm
      obtain ⟨rfl, rfl⟩ | hw := hm
      · omega
      exact he.mp (by omega) u v hw
    intro hh
    rw [hh a b (Or.inl ⟨rfl, rfl⟩), he.mpr (fun u v h => hh u v (Or.inr h))]

theorem fee_comparison {V : Type*} (c d : V → V → ℕ) (h : ∀ u v, c u v ≤ d u v)
    (a : V) (xs : List V) :
    fee c xs ≤ fee d xs ∧
    (fee c xs = fee d xs ↔ ∀ u v, (u, v) ∈ (Pairs a xs).tail → c u v = d u v) := by
  cases xs with
  | nil => simp [fee, Pairs]
  | cons b xs => simpa [fee, Pairs] using transit_comparison c d h b xs

theorem cost_comparison {V : Type*} (c d : V → V → ℕ) (h : ∀ u v, c u v ≤ d u v)
    (t : Trace V) :
    t.cost c ≤ t.cost d ∧
    (t.cost c = t.cost d ↔ ∀ u v, (u, v) ∈ t.inside → c u v = d u v) := by
  induction t with
  | tip => simp [Trace.cost, Trace.inside]
  | fork r xs a ys b ha hb =>
    obtain ⟨hlx, hex⟩ := fee_comparison c d h r xs
    obtain ⟨hly, hey⟩ := fee_comparison c d h r ys
    obtain ⟨hla, hea⟩ := ha
    obtain ⟨hlb, heb⟩ := hb
    simp only [Trace.cost, Trace.inside, List.mem_append]
    refine ⟨by omega, ?_⟩
    constructor
    · intro he u v hm
      rcases hm with ((hx | hy) | ha) | hb
      · exact hex.mp (by omega) u v hx
      · exact hey.mp (by omega) u v hy
      · exact hea.mp (by omega) u v ha
      exact heb.mp (by omega) u v hb
    intro hh
    rw [hex.mpr (fun u v h => hh u v (by tauto)), hey.mpr (fun u v h => hh u v (by tauto)),
      hea.mpr (fun u v h => hh u v (by tauto)), heb.mpr (fun u v h => hh u v (by tauto))]

theorem switching_bound {V : Type*} {N : RankedNetwork V} {L : Set V} {p : Switching N}
    {t : Trace V} (hs : Sinks N L) (ht : t.legal p.arc) (hl : t.gene.labels L) :
    t.budget N L ≤ t.dc p L ∧
    (t.budget N L = t.dc p L ↔ ∀ u v, (u, v) ∈ t.inside →
      flag N L u v = 0 → ¬Other p L u v) := by
  obtain ⟨hle, he⟩ := cost_comparison (flag N L) (charge p L) (flag_le_charge L p) t
  unfold Trace.budget Trace.dc
  rw [display_cost hs ht hl]
  refine ⟨by omega, ?_⟩
  constructor
  · intro h u v hm hf ho
    have heq := he.mp (by omega) u v hm
    simp [hf, charge, bit, ho] at heq
  intro h
  have heq : t.cost (flag N L) = t.cost (charge p L) := by
    apply he.mpr
    intro u v hm
    by_cases hx : Reaches N L (Keep N u v)
    · have hf : flag N L u v = 0 := by simp [flag, bit, hx]
      simp [hf, charge, bit, h u v hm hf]
    have ho : Other p L u v := Classical.byContradiction fun ho => hx ((keep_iff N L u v).mpr ⟨p, ho⟩)
    simp [charge, flag, bit, ho, hx]
  rw [heq]

end

end SwitchingPruning
