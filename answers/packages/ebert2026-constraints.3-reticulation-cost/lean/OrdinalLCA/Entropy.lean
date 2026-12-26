module

public import OrdinalLCA.Upper
public import OrdinalLCA.MatrixModel

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace MatrixModel

variable {r n : ℕ} (A : Square r) (e : V r ≃ Fin n)

lemma goes (t : Taxa r) : graph A e (e (.inl t)) (e (.inr none)) = true := by
  apply (edge A e).mpr
  cases t <;> trivial

lemma root : rooted (graph A e) := by
  refine ⟨e (.inl none), ?_⟩
  have hp (p : Side r) : Below (graph A e) (e (.inl (some p))) (e (.inl none)) :=
    Below.edge ((edge A e).mpr trivial)
  intro v
  obtain ⟨x, rfl⟩ := e.surjective v
  rcases x with (_|p)|(_|p)
  · exact Below.refl _
  · exact hp p
  · exact Below.edge (goes A e _)
  exact (Below.edge ((edge A e).mpr (show arc A (.inl (some p)) (.inr (some p)) from rfl))).trans
    (hp p)

lemma leaves (v : Fin n) : outdegree (graph A e) v = 0 ↔ ∃ a, labels e a = v := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := e.surjective v
    cases x with
    | inl t =>
      exact False.elim (Nat.ne_of_gt (card_pos.mpr ⟨e (.inr none), mem_filter.mpr ⟨mem_univ _, goes A e t⟩⟩) h)
    | inr t => exact ⟨t, rfl⟩
  rintro ⟨a, rfl⟩
  exact tip A e a

lemma rows (mode : Mode) (ht : Topological (graph A e)) :
    conforms (table A mode) (graph A e) (labels e) := by
  constructor
  · rintro _ _ ⟨i, j, rfl, rfl, h⟩
    refine ⟨_, _, lca A e (.inr j), lca A e (.inl i), ?_⟩
    rw [ite_eq_right (no_reverse A mode i j)]
    exact ⟨(paths A e i j).mpr h, by simp⟩
  rintro _ _ ⟨i, j, rfl, rfl, h⟩
  refine ⟨fun _ => ⟨_, _, lca A e (.inr j), lca A e (.inl i)⟩, ?_⟩
  intro u v hu hv he
  have atpair (p : Side r) (x : Fin n) (hx : LCA (graph A e) (labels e none) (labels e (some p)) x) :
      x = e (.inl (some p)) := by
    have hp := lca A e p
    exact (hx.2.2 _ hp.1 hp.2.1).eq (hp.2.2 _ hx.1 hx.2.1) ht
  rw [atpair (.inr j) u hu, atpair (.inl i) v hv] at he
  exact False.elim (Bool.false_ne_true (h.symm.trans ((paths A e i j).mp he)))

end MatrixModel

open MatrixModel

theorem table_realizable {r : ℕ} (A : Square r) (mode : Mode) :
    ∃ (n : ℕ) (E : Edges n) (l : Taxa r ↪ Fin n), network (table A mode) E l := by
  obtain ⟨e, he⟩ := Routing.ranked (stage (r := r))
  have ht := ordered A e he
  exact ⟨_, graph A e, labels e, ht, root A e, leaves A e, rows A e mode ht⟩

theorem table_lower (r budget : ℕ) (mode : Mode)
    (h : entropyBound (2*r + 1) budget < 2^(r*r)) :
    ∃ A : Square r, ¬ feasible (table A mode) budget ∧
      ∀ s, 0 < s → feasible (table A mode) (blockBound (6*r+2) s) := by
  have ex : ∃ A : Square r, ¬ feasible (table A mode) budget := by
    by_contra! hall
    apply h.not_ge
    have hbound := cost_entropy (fun A : Square r => table A mode) budget hall (by
      intro A B n E l ha hb
      funext i j
      exact Bool.eq_iff_iff.mpr ⟨determines ha hb, determines hb ha⟩)
    simpa [Square, Taxa, Side, Fintype.card_fun, ← pow_mul, two_mul] using hbound
  obtain ⟨A, ha⟩ := ex
  obtain ⟨n, E, l, hg⟩ := table_realizable A mode
  refine ⟨A, ha, fun s hs => ?_⟩
  have hm : modelSize (Taxa r) (Side r) = 6*r+2 := by
    simp [modelSize, Taxa, Side]
    omega
  rw [← hm]
  exact block_upper _ E l hg s hs

end OrdinalLCA
