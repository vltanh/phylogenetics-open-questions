module

public import OrdinalLCA.BoundDefs

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

theorem merge_mass {m w : ℕ} (degree : Fin m → ℕ)
    (hsources : (Finset.univ.filter fun v => degree v = 0).card = w)
    (hedges : (∑ v, degree v) = m - 1) (hnonempty : 0 < m) :
    (∑ v, (degree v - 1)) = w - 1 := by
  have hz : ∑ v, (if degree v = 0 then 1 else 0 : ℕ) = w := by
    rwa [← card_filter]
  have hd (v : Fin m) :
      (degree v - 1) + 1 = degree v + (if degree v = 0 then 1 else 0) := by
    split <;> omega
  have h := sum_congr (s₁ := univ) rfl (fun v _ => hd v)
  rw [sum_add_distrib, sum_add_distrib, hz, hedges] at h
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  omega

theorem adjacent_interval_endpoint {V : Type} [PartialOrder V] (layer : Set V)
    (antichain : ∀ a ∈ layer, ∀ b ∈ layer, a ≤ b → a = b)
    (target v : V) (target_mem : target ∈ layer)
    (upper : target ≤ v) (lower : ∃ a ∈ layer, v ≤ a) :
    v = target := by
  obtain ⟨a, ha, hv⟩ := lower
  exact le_antisymm (hv.trans_eq (antichain target target_mem a ha (upper.trans hv)).symm) upper

theorem guard_budget {h g : ℕ} (width : Fin h → ℕ)
    (assigned : (Σ i : Fin h, Fin (width i - 2)) ↪ Fin g) :
    guardBound width ≤ g := by
  simpa [guardBound, Fintype.card_sigma] using Fintype.card_le_of_embedding assigned

variable {n : ℕ} {E : Edges n} {a b c : Fin n}

lemma Below.refl (a : Fin n) : Below E a a := Relation.ReflTransGen.refl

lemma Below.edge (h : E a b = true) : Below E b a := Relation.ReflTransGen.single h

lemma Below.trans (h : Below E a b) (g : Below E b c) : Below E a c :=
  Relation.ReflTransGen.trans g h

lemma Below.le (h : Below E a b) (top : Topological E) : b ≤ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (top _ _ h).le

lemma Below.eq (h : Below E a b) (g : Below E b a) (top : Topological E) : a = b :=
  le_antisymm (g.le top) (h.le top)

lemma Below.first (h : Below E a b) (hn : b ≠ a) :
    ∃ c, E b c = true ∧ Below E a c :=
  (Relation.ReflTransGen.cases_head h).resolve_left hn

lemma Below.last (h : Below E a b) (hn : a ≠ b) :
    ∃ c, Below E c b ∧ E c a = true :=
  (Relation.ReflTransGen.cases_tail h).resolve_left hn

lemma single_parent (one : indegree E a = 1) (h : E b a = true) (g : E c a = true) : b = c := by
  obtain ⟨v, hv⟩ := card_eq_one.mp one
  have he (u) (hu : E u a = true) : u = v :=
    mem_singleton.mp (hv ▸ mem_filter.mpr ⟨mem_univ u, hu⟩ :
      u ∈ ({v} : Finset (Fin n)))
  exact (he _ h).trans (he _ g).symm

lemma Below.lift (h : Below E a b) (hn : a ≠ b) (e : E c a = true)
    (one : indegree E a = 1) : Below E c b := by
  obtain ⟨d, hd, ed⟩ := h.last hn
  exact single_parent one ed e ▸ hd

lemma Below.leaf (h : Below E a b) (ht : outdegree E b = 0) : a = b := by
  by_contra hn
  obtain ⟨d, ed, _⟩ := h.first (Ne.symm hn)
  exact Nat.ne_of_gt (card_pos.mpr ⟨d, mem_filter.mpr ⟨mem_univ d, ed⟩⟩ :
    outdegree E b > 0) ht

lemma quota_le {cap width c : ℕ} (hc : 2 ≤ cap) (h : width - 1 ≤ c * (cap - 1)) :
    mergerQuota cap width ≤ c := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (show 0 < cap - 1 by omega)).mpr
  rw [Nat.succ_mul]
  omega

lemma guard_le {cap width c : ℕ} (hc : 2 ≤ cap) (h : width - 1 ≤ (c + 1) * (cap - 1)) :
    guardQuota cap width ≤ c := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (show 0 < cap - 1 by omega)).mpr
  rw [Nat.add_mul, one_mul] at h
  rw [Nat.succ_mul]
  omega

end OrdinalLCA
