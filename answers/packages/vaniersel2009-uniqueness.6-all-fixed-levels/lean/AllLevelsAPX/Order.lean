module

public import AllLevelsAPX.Regions

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {a b c x u v i j n : ℕ} {label : ℕ → ℕ}

theorem earlier_mark (rt : rooted N.toGraph)
    (dom : Dominates N.toGraph u (N.leaf a)) (ub : N.toGraph.anc u (N.leaf b))
    (early : height N.toGraph v ≤ height N.toGraph u) (ne : v ≠ u)
    (va : mark N v a) : mark N v b := by
  have notAfter : ¬ N.toGraph.anc u v := by
    intro uv
    rcases uv.cases_head with h|⟨w, hw, path⟩
    · exact ne h.symm
    · exact (height_step rt hw).not_ge ((height_mono path).trans early)
  obtain ⟨q,r,t,pq,qa,rest⟩ := va
  exact ⟨q,r,t,pq, (dom _ _ pq qa notAfter).trans ub, rest⟩

theorem Precedes.irrefl (N : Network) (a : ℕ) : ¬Precedes N a a := by
  rintro ⟨_, _, no, yes, _⟩
  exact no yes

theorem Precedes.trans (p : Precedes N a b) (q : Precedes N b c) : Precedes N a c := by
  obtain ⟨u, hu, na, hb, ab⟩ := p
  obtain ⟨v, hv, nb, hc, bc⟩ := q
  rcases le_total (height N.toGraph u) (height N.toGraph v) with le|le
  · exact ⟨u, hu, na, bc u hu le hb,
      fun w hw lt h => bc w hw (lt.trans le) (ab w hw lt h)⟩
  · exact ⟨v, hv, fun h => nb (ab v hv le h), hc,
      fun w hw lt h => bc w hw lt (ab w hw (lt.trans le) h)⟩

theorem rank_separated {a b : ℕ} (hi : i < n) (_hj : j < n) (lt : a < b) :
    a * (n+1) + i < b * (n+1) + j := by
  have h := Nat.mul_le_mul_right (n+1) lt
  rw [Nat.succ_mul] at h
  omega

theorem order_injective (N : Network) (n : ℕ) (label : ℕ → ℕ) :
    Set.InjOn (orderOf N n label) (↑(range n) : Set ℕ) := by
  intro i hi j hj eq
  simp only [mem_coe, mem_range] at hi hj
  let r := fun t => ((range n).filter (fun q => Precedes N (label q) (label t))).card
  change r i * (n+1) + i = r j * (n+1) + j at eq
  rcases lt_trichotomy (r i) (r j) with h|h|h
  · exact False.elim ((rank_separated hi hj h).ne eq)
  · rwa [h, Nat.add_right_inj] at eq
  · exact False.elim ((rank_separated hj hi h).ne eq.symm)

theorem order_respects (hi : i < n) (hj : j < n)
    (ab : Precedes N (label i) (label j)) :
    orderOf N n label i < orderOf N n label j := by
  apply rank_separated hi hj
  apply card_lt_card
  constructor
  · intro v hv
    obtain ⟨hv, precedes⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv, precedes.trans ab⟩
  · intro sub
    exact Precedes.irrefl _ _ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_range.mpr hi, ab⟩))).2

theorem side_precedence (rt : rooted N.toGraph) (R : Region N u a x)
    (path : N.toGraph.anc u (N.leaf b))
    (bit : mark N u b) : Precedes N a b := by
  refine ⟨u, R.tail, R.unmarked rt, bit, ?_⟩
  intro v _ he hv
  have ne : v ≠ u := by rintro rfl; exact R.unmarked rt hv
  exact earlier_mark rt (R.dominates rt) path he ne hv

end AllLevelsAPX
