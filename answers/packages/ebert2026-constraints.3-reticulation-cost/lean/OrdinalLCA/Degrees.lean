module

public import OrdinalLCA.Indexed
public import OrdinalLCA.Wiring

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Cell

variable {W : ℕ → ℕ} {k i x : ℕ} {a : Node W k}

private lemma shifted_one (hi : i < k) (p : Node W k → Prop) [DecidablePred p]
    (b : ℕ) (hb : b ≤ span (W i)) (h : ∀ u, p u ↔ u.val = start W i + b) :
    (univ.filter p).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨atCell W hi b hb, ?_⟩
  ext v
  simp only [mem_filter, mem_univ, true_and, h, mem_singleton, Fin.ext_iff, atCell]

private lemma shifted_two (hi : i < k) (p : Node W k → Prop) [DecidablePred p]
    (b c : ℕ) (hb : b ≤ span (W i)) (hc : c ≤ span (W i)) (hne : b ≠ c)
    (h : ∀ u, p u ↔ u.val = start W i + b ∨ u.val = start W i + c) :
    (univ.filter p).card = 2 := by
  apply card_eq_two.mpr
  refine ⟨atCell W hi b hb, atCell W hi c hc, ?_, ?_⟩
  · simp [Fin.ext_iff, atCell, hne]
  · ext v
    simp only [mem_filter, mem_univ, true_and, h, mem_insert, mem_singleton, Fin.ext_iff, atCell]

lemma entry_degree (W : ℕ → ℕ) (k : ℕ) :
    indegree (graph W k) (entrance W k) = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
  have he := graph_order W k _ _ (mem_filter.mp hv).2
  exact (Nat.not_lt_zero _) (Fin.lt_def.mp he)

lemma in_degree (hw : 0 < W i) (hi : i < k) (hx : 0 < x)
    (hx' : x ≤ span (W i)) (ha : a.val = start W i + x) :
    indegree (graph W k) a = if hybrid (W i) x then 2 else 1 := by
  obtain hh | hh := parents hw hx hx'
  · obtain ⟨hn, b, hb⟩ := hh
    rw [ite_eq_right hn]
    have he := arc_info ((hb b).mpr rfl)
    apply shifted_one hi _ b (he.1.trans_le hx').le
    intro v
    rw [graph_in hi hx hx' ha]
    simp [hb]
  · obtain ⟨hn, b, c, hne, he⟩ := hh
    rw [ite_eq_left hn]
    have hb := arc_info ((he b).mpr (.inl rfl))
    have hc := arc_info ((he c).mpr (.inr rfl))
    apply shifted_two hi _ b c (hb.1.trans_le hx').le (hc.1.trans_le hx').le hne
    intro v
    rw [graph_in hi hx hx' ha]
    simp [he, and_or_left, exists_or]

lemma end_degree (W : ℕ → ℕ) (k : ℕ) :
    outdegree (graph W k) (finish W k) = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
  have he := Fin.lt_def.mp (graph_order W k _ _ (mem_filter.mp hv).2)
  change start W k < v.val at he
  omega

lemma dead_degree (hi : i < k) (hx : boundary (W i) ≤ x)
    (hx' : x < span (W i)) (ha : a.val = start W i + x) :
    outdegree (graph W k) a = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
  obtain ⟨_, _, he⟩ := (graph_out hi hx' ha).mp (mem_filter.mp hv).2
  exact (arc_info he).2.1.not_ge hx

def safe {n : ℕ} (E : Edges n) (a : Fin n) : Prop :=
  (∃ b, E a b = true ∧ indegree E b = 1) ∧
  ∀ b c, b ≠ c → E a b = true → E a c = true → indegree E b = 1 ∨ outdegree E c = 0

lemma active_degree (hw : 0 < W i) (hi : i < k) (hx : x < boundary (W i))
    (ha : a.val = start W i + x) :
    outdegree (graph W k) a = (if hybrid (W i) x then 1 else 2) ∧ safe (graph W k) a := by
  have hx' := hx.trans (boundaries hw).2
  have good (j : ℕ) (he : arc (W i) x j) (hn : ¬ hybrid (W i) j)
      (b : Node W k) (hb : b.val = start W i + j) : indegree (graph W k) b = 1 := by
    rw [in_degree hw hi ((Nat.zero_le x).trans_lt (arc_info he).1) (arc_info he).2.2 hb,
      ite_eq_right hn]
  obtain hh | hh := children hw hx
  · obtain ⟨hh, j, hn, he⟩ := hh
    rw [ite_eq_left hh]
    have hj := (arc_info ((he j).mpr rfl)).2.2
    have hc (b : Node W k) : graph W k a b = true ↔ b.val = start W i + j := by
      rw [graph_out hi hx' ha]
      simp [he]
    refine ⟨shifted_one hi _ j hj hc, ⟨atCell W hi j hj, (hc _).mpr rfl,
      good j ((he j).mpr rfl) hn _ rfl⟩, ?_⟩
    exact fun b _ _ hb _ => Or.inl (good j ((he j).mpr rfl) hn b ((hc b).mp hb))
  · obtain ⟨hh, j, l, hne, hn, hy, he⟩ := hh
    rw [ite_eq_right hh]
    have hj := (he j).mpr (.inl rfl)
    have hl := (he l).mpr (.inr rfl)
    have hj' := (arc_info hj).2.2
    have hc (b : Node W k) :
        graph W k a b = true ↔ b.val = start W i + j ∨ b.val = start W i + l := by
      rw [graph_out hi hx' ha]
      simp [he, and_or_left, exists_or]
    refine ⟨shifted_two hi _ j l hj' (arc_info hl).2.2 hne hc,
      ⟨atCell W hi j hj', (hc _).mpr (.inl rfl), good j hj hn _ rfl⟩, ?_⟩
    intro b c hbc hb hc'
    rcases (hc b).mp hb with hbj | hbl
    · exact Or.inl (good j hj hn b hbj)
    rcases hy with hd | hn'
    · have hcj := ((hc c).mp hc').resolve_right (fun hcl => hbc (Fin.ext (hbl.trans hcl.symm)))
      exact Or.inr (dead_degree hi hd.1 hd.2 hcj)
    · exact Or.inl (good l hl hn' b hbl)

end Cell
end OrdinalLCA
