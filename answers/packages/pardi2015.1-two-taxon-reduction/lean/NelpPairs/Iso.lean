import NelpPairs.Defs

namespace NelpPairs

variable {n k m : ℕ} {N : Network n m} {M : Network k m}

namespace Rect

private def extend (f : ↥N.graph.vertices ≃ ↥M.graph.vertices) (u : Vert n) : Vert k :=
  if h : u ∈ N.graph.vertices then (f ⟨u, h⟩).val else M.graph.root

private def relabel (g : Vert n → Vert k) (p : WeightedPath n) : WeightedPath k :=
  p.map fun e => (g e.1, e.2.1, g e.2.2)

private theorem relabel_length (g : Vert n → Vert k) (p : WeightedPath n) :
    pathLength (relabel g p) = pathLength p := by
  simp [pathLength, relabel, Function.comp_def]

private theorem relabel_path (f : ↥N.graph.vertices ≃ ↥M.graph.vertices)
    (hf : ∀ a b, N.graph.weights a.val b.val = M.graph.weights (f a).val (f b).val)
    {u v : Vert n} {p : WeightedPath n} (hp : follows N.graph u v p) :
    follows M.graph (extend f u) (extend f v) (relabel (extend f) p) ∧
    relabel (extend f.symm) (relabel (extend f) p) = p := by
  induction p generalizing u with
  | nil =>
    simp only [follows] at hp
    subst u
    exact ⟨by simp [relabel, follows], rfl⟩
  | cons e p ih =>
    obtain ⟨a,l,b⟩ := e
    simp only [follows] at hp
    obtain ⟨rfl, hl, hp⟩ := hp
    obtain ⟨ha,hb⟩ := N.arcEndpoints u b ⟨l,hl⟩
    have inv : ∀ t ∈ N.graph.vertices, extend f.symm (extend f t) = t := by
      intro t ht
      simp [extend, ht]
    obtain ⟨hpath, hback⟩ := ih hp
    refine ⟨?_, ?_⟩
    · change follows _ _ _ ((extend f u, l, extend f b) :: relabel (extend f) p)
      rw [follows]
      refine ⟨rfl, ?_, hpath⟩
      simpa [extend,ha,hb] using
        (show l ∈ M.graph.weights (f ⟨u,ha⟩).val (f ⟨b,hb⟩).val from
          hf ⟨u,ha⟩ ⟨b,hb⟩ ▸ hl)
    · change (extend f.symm (extend f u), l, extend f.symm (extend f b)) ::
          relabel (extend f.symm) (relabel (extend f) p) = _
      rw [inv u ha, inv b hb, hback]

theorem pull_nelp (f : ↥N.graph.vertices ≃ ↥M.graph.vertices)
    (hf : ∀ a b, N.graph.weights a.val b.val = M.graph.weights (f a).val (f b).val)
    (h : Nelp M) : Nelp N := by
  intro u v p q hp hq he
  obtain ⟨hp', hbp⟩ := relabel_path f hf hp
  obtain ⟨hq', hbq⟩ := relabel_path f hf hq
  have eq := h _ _ _ _ hp' hq' (by simpa only [relabel_length] using he)
  rw [← hbp, ← hbq, eq]

end Rect

theorem isomorphic_nelp (e : Isomorphic N M) : Nelp N ↔ Nelp M := by
  obtain ⟨f, _, _, hw⟩ := e
  exact ⟨Rect.pull_nelp f.symm (fun a b => by simp [hw]), Rect.pull_nelp f hw⟩

end NelpPairs
