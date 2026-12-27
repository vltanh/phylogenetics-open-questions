import NelpPairs.Defs
import NelpPairs.IntegerPath

namespace NelpPairs

variable {n m k : ℕ}

namespace Arith

variable {f : ℝ → ℝ} {G : Graph n} {N : Network n m} {d : ℕ}

private noncomputable def reweight (G : Graph n) (f : ℝ → ℝ) : Graph n := by
  classical
  exact { G with weights := fun u v => (G.weights u v).image f }

private lemma arc_reweight (u v : Vert n) :
    arc (reweight G f) u v ↔ arc G u v := Finset.image_nonempty

private lemma relabel_follows {u v : Vert n} {p : WeightedPath n} (hp : follows G u v p) :
    follows (reweight G f) u v (p.map (relabel f)) := by
  induction p generalizing u with
  | nil => exact hp
  | cons e p ih =>
    obtain ⟨rfl, hl, hp⟩ := hp
    exact ⟨rfl, Finset.mem_image.mpr ⟨e.2.1, hl, rfl⟩, ih hp⟩

private lemma follows_lift {u v : Vert n} {p : WeightedPath n}
    (hp : follows (reweight G f) u v p) :
    ∃ q, follows G u v q ∧ p = q.map (relabel f) := by
  induction p generalizing u with
  | nil => exact ⟨[], hp, rfl⟩
  | cons e p ih =>
    obtain ⟨a, l, b⟩ := e
    obtain ⟨rfl, hl, hp⟩ := hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨q, hq, rfl⟩ := ih hp
    exact ⟨(u, i, b) :: q, ⟨rfl, hi, hq⟩, rfl⟩

private lemma compatible_relabel (hf : Function.Injective f) (p q : WeightedPath n) :
    compatible (p.map (relabel f)) (q.map (relabel f)) ↔ compatible p q := by
  constructor
  · intro h e he b hb heq
    exact relabel_injective hf
      (h _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem hb) heq)
  · intro h e he b hb heq
    obtain ⟨e, hep, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, hbq, rfl⟩ := List.mem_map.mp hb
    exact congrArg (relabel f) (h e hep b hbq heq)

private noncomputable def Preserves.network (h : Preserves N f d) : Network n m where
  graph := reweight N.graph f
  labels := N.labels
  rooted := by
    refine ⟨N.rooted.1, fun v hv => ?_⟩
    obtain ⟨p, hp⟩ := N.rooted.2 v hv
    exact ⟨_, relabel_follows hp⟩
  acyclic := fun u hcyc => N.acyclic u
    (Relation.TransGen.mono (fun a b => (arc_reweight a b).mp) u u hcyc)
  noIncomingRoot := fun u ha => N.noIncomingRoot u ((arc_reweight _ _).mp ha)
  arcEndpoints := fun u v ha => N.arcEndpoints u v ((arc_reweight _ _).mp ha)
  positive := by
    intro u v l hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨i, hi, he, _⟩ := h.lengths u v a ha
    rw [he]
    exact_mod_cast hi
  leaves := by
    intro v
    simp only [Sink, arc_reweight]
    exact N.leaves v

private lemma Preserves.same (h : Preserves N f d) : sameShape N h.network :=
  ⟨rfl, rfl, rfl, fun _ _ => (Finset.card_image_iff.mpr h.inj.injOn).symm⟩

private lemma Preserves.integer (h : Preserves N f d) : integerLengths h.network d := by
  intro u v l hl
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
  exact h.lengths u v a ha

private lemma Preserves.free (h : Preserves N f d) : FunnelFree h.network ↔ FunnelFree N := by
  simp only [FunnelFree, network, arc_reweight]
  rfl

/-- The comparison constraints preserve collisions between paths with arbitrary endpoints. -/
private lemma Preserves.nelp (h : Preserves N f d) : Nelp h.network ↔ Nelp N := by
  constructor
  · intro hn u v p q hp hq he
    have hm : p.map (relabel f) = q.map (relabel f) :=
      hn u v _ _ (relabel_follows hp) (relabel_follows hq)
        (by rw [h.length hp, h.length hq, he])
    exact (List.map_inj_right (f := relabel f) (fun _ _ h₁ => relabel_injective h.inj h₁)).mp hm
  · intro hn u v p q hp hq he
    obtain ⟨a, ha, rfl⟩ := follows_lift hp
    obtain ⟨b, hb, rfl⟩ := follows_lift hq
    rw [h.length ha, h.length hb] at he
    exact congrArg _ (hn u v a b ha hb (h.inj he))

private def code (f : ℝ → ℝ) (D : FullTreeCode m) : FullTreeCode m :=
  (fun x => f (D.1 x), fun x y => f (D.2 x y))

private lemma Preserves.displays (h : Preserves N f d) (D : FullTreeCode m) :
    Displays h.network D ↔ ∃ C, Displays N C ∧ D = code f C := by
  constructor
  · rintro ⟨p, hp, hc, h₁, h₂⟩
    choose q hq he using fun x => follows_lift (hp x)
    let C : FullTreeCode m :=
      (fun x => pathLength (q x), fun x y => commonPrefixLength (q x) (q y))
    refine ⟨C, ⟨q, hq, ?_, fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
    · intro x y
      apply (compatible_relabel h.inj _ _).mp
      rw [← he, ← he]
      exact hc x y
    · apply Prod.ext
      · funext x
        rw [h₁, he, h.length (hq x)]
        rfl
      · funext x y
        rw [h₂, he, he, h.shared_length (hq x)]
        rfl
  · rintro ⟨C, ⟨q, hq, hc, h₁, h₂⟩, rfl⟩
    refine ⟨fun x => (q x).map (relabel f), fun x => relabel_follows (hq x),
      fun x y => (compatible_relabel h.inj _ _).mpr (hc x y), ?_, ?_⟩
    · intro x
      exact (congrArg f (h₁ x)).trans (h.length (hq x)).symm
    · intro x y
      exact (congrArg f (h₂ x y)).trans (h.shared_length (hq x) (q y)).symm

/-- Relabelling by bounded integers preserves the network shapes and each NELP
status. A common map on tree depths preserves equality of the display sets. -/
theorem integer_reweight (N : Network n m) (M : Network k m) (hObs : Indistinguishable N M) :
    let d := sizeLengths N + sizeLengths M
    ∃ (N' : Network n m) (M' : Network k m),
      sameShape N N' ∧ sameShape M M' ∧
      (FunnelFree N' ↔ FunnelFree N) ∧ (FunnelFree M' ↔ FunnelFree M) ∧
      (Nelp N' ↔ Nelp N) ∧ (Nelp M' ↔ Nelp M) ∧ Indistinguishable N' M' ∧
      integerLengths N' d ∧ integerLengths M' d := by
  obtain ⟨f, h, g⟩ := common_relabelling N M
  refine ⟨h.network, g.network, h.same, g.same, h.free, g.free,
    h.nelp, g.nelp, ?_, h.integer, g.integer⟩
  intro D
  rw [h.displays, g.displays]
  exact exists_congr fun C => and_congr_left fun _ => hObs C

end Arith

/-- **Theorem 6** (`thm:integer`). Finite integer lengths for a counterexample. -/
theorem integer_witness (N : Network n m) (M : Network k m)
    (hN : FunnelFree N) (hM : FunnelFree M)
    (hMix : ¬ Nelp N ∧ Nelp M) (hObs : Indistinguishable N M) :
    let d := sizeLengths N + sizeLengths M
    ∃ (N' : Network n m) (M' : Network k m),
      sameShape N N' ∧ sameShape M M' ∧ FunnelFree N' ∧ FunnelFree M' ∧
      ¬ Nelp N' ∧ Nelp M' ∧ Indistinguishable N' M' ∧
      integerLengths N' d ∧ integerLengths M' d := by
  obtain ⟨N', M', sN, sM, fN, fM, nN, nM, obs, iN, iM⟩ := Arith.integer_reweight N M hObs
  exact ⟨N', M', sN, sM, fN.mpr hN, fM.mpr hM, mt nN.mp hMix.1, nM.mpr hMix.2, obs, iN, iM⟩

end NelpPairs
