module

public import MuAlignment.Results

@[expose] public section

open scoped Classical

namespace MuAlignment

variable {n gap : ℕ} {G H : Network n}

private theorem inverse_preserves (f : G.Vertex ≃ H.Vertex) (hf : ArcIso G H f) :
    ArcIso H G f.symm := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hf.1, f.symm_apply_apply]
  · intro i
    rw [← hf.2.1 i, f.symm_apply_apply]
  · intro u v
    simpa using (hf.2.2 (f.symm u) (f.symm v)).symm

private theorem path_map (f : G.Vertex ≃ H.Vertex) (hf : ArcIso G H f)
    {u v : G.Vertex} {path : List G.Vertex} (h : G.IsPath u v path) :
    H.IsPath (f u) (f v) (path.map f) := by
  refine ⟨by simp [h.1], by simp [h.2.1], ?_⟩
  intro e he
  rw [← List.map_drop, List.zip_map] at he
  obtain ⟨edge, hm, rfl⟩ := List.mem_map.mp he
  change H.arc (f edge.1) (f edge.2) = true
  rw [← hf.2.2 edge.1 edge.2]
  exact h.2.2 edge hm

theorem mu_preserved_by_iso (G H : Network n) (f : G.Vertex ≃ H.Vertex) (hf : ArcIso G H f)
    (u : G.Vertex) : G.mu u = H.mu (f u) := by
  funext i
  apply Nat.card_congr
  refine ⟨fun p => ⟨p.val.map f, hf.2.1 i ▸ path_map f hf p.property⟩,
    fun p => ⟨p.val.map f.symm, ?_⟩, ?_, ?_⟩
  · have hh := path_map f.symm (inverse_preserves f hf) p.property
    simpa [← hf.2.1 i] using hh
  · intro p
    apply Subtype.ext
    simp [List.map_map, Function.comp_def]
  · intro p
    apply Subtype.ext
    simp [List.map_map, Function.comp_def]

private def isoMatching (f : G.Vertex ≃ H.Vertex) (hf : ArcIso G H f) : Matching G H := by
  let graph := (@Finset.univ G.Vertex G.finite).map
    ⟨fun u => (u, f u), fun _ _ h => congrArg Prod.fst h⟩
  have mem (u : G.Vertex) (v : H.Vertex) : (u, v) ∈ graph ↔ f u = v := by
    simp only [graph, Finset.mem_map, Finset.mem_univ, true_and]
    change (∃ a : G.Vertex, (a, f a) = (u, v)) ↔ f u = v
    simp
  exact ⟨graph, (mem _ _).mpr hf.1, fun i => (mem _ _).mpr (hf.2.1 i),
    fun u v w h₁ h₂ => ((mem u v).mp h₁).symm.trans ((mem u w).mp h₂),
    fun u v w h₁ h₂ => f.injective (((mem u w).mp h₁).trans ((mem v w).mp h₂).symm)⟩

private theorem mem_isoMatching (f : G.Vertex ≃ H.Vertex) (hf : ArcIso G H f)
    (u : G.Vertex) (v : H.Vertex) :
    (u, v) ∈ (isoMatching f hf).val ↔ f u = v := by
  simp only [isoMatching, Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ a : G.Vertex, (a, f a) = (u, v)) ↔ f u = v
  simp

private theorem isoMatching_weight_zero (f : G.Vertex ≃ H.Vertex) (hf : ArcIso G H f)
    (gap : ℕ) (hg : 0 < gap) : weight gap G H (isoMatching f hf) = 0 := by
  have hei := @Fintype.card_congr G.Vertex H.Vertex G.finite H.finite f
  have hcard : (isoMatching f hf).val.card = @Fintype.card G.Vertex G.finite := by
    simp [isoMatching]
  have hsum : (isoMatching f hf).val.sum (fun uv => cappedCost gap (G.mu uv.1) (H.mu uv.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have heq := (mem_isoMatching f hf e.1 e.2).mp he
    apply (cappedCost_eq_zero_iff gap hg _ _).mpr
    simpa [heq] using mu_preserved_by_iso G H f hf e.1
  simp [weight, hsum, hcard, hei]

theorem isomorphic_implies_zero_distance (G H : Network n) (gap : ℕ) (hg : 0 < gap)
    (hiso : Isomorphic G H) : distance gap G H = 0 := by
  obtain ⟨f, hf⟩ := hiso
  exact Nat.eq_zero_of_le_zero (csInf_le (OrderBot.bddBelow _)
    ⟨isoMatching f hf, isoMatching_weight_zero f hf gap hg⟩)

theorem zero_optimum_has_iso (G H : Network n) (gap : ℕ) (hg : 0 < gap)
    (available : Nonempty (Matching G H))
    (source_separation : G.muMultiplicity = H.muMultiplicity → Isomorphic G H)
    (zero : distance gap G H = 0) :
    ∃ matching : Matching G H, weight gap G H matching = 0 ∧
      ∃ f : G.Vertex ≃ H.Vertex, ArcIso G H f ∧
        ∀ u v, (u, v) ∈ matching.val ↔ f u = v := by
  obtain ⟨f, hf⟩ := zero_distance_implies_iso G H gap hg available source_separation zero
  exact ⟨isoMatching f hf, isoMatching_weight_zero f hf gap hg, f, hf, mem_isoMatching f hf⟩

end MuAlignment
