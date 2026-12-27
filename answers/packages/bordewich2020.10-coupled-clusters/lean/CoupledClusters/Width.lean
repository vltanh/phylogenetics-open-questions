module
public import CoupledClusters.Reductions

@[expose] public noncomputable section

open Finset
namespace CoupledClusters

def copiedVertices (q : ℕ) (verts : Finset V) : Finset V :=
  (range q).biUnion (fun j => verts.image (copyV j))

def copiedArcs (q : ℕ) (arcs : Finset Arc) : Finset Arc :=
  (range q).biUnion (fun j => arcs.image (fun e => (copyV j e.1, copyV j e.2)))

private theorem copy_same_source {i j : ℕ} {x y : V} (h : copyV i x = copyV j y) : x = y := by
  cases x <;> cases y <;> simp [copyV] at h ⊢
  · exact h
  · exact h.2

/-- Replicating the original bags decomposes the copies identified at labelled leaves. -/
theorem width_copied {verts : Finset V} {arcs : Finset Arc} {w q : ℕ} (positive : 0 < q)
    (decomp : WidthAtMost verts arcs w) :
    WidthAtMost (copiedVertices q verts) (copiedArcs q arcs) (q * (w + 1) - 1) := by
  obtain ⟨B, hCount, hOrder, hBags, hVertices, hEdges, hTree⟩ := decomp
  refine ⟨{B with bag := fun i => copiedVertices q (B.bag i)}, hCount, hOrder, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hsubset : B.bag i ⊆ verts := (hBags i hi).1
    refine ⟨biUnion_subset.mpr (fun j hj => ?_), ?_⟩
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨j, hj, mem_image_of_mem _ (hsubset hx)⟩
    · have bound : (copiedVertices q (B.bag i)).card ≤ q * (w + 1) := by
        unfold copiedVertices
        apply (card_biUnion_le_card_mul _ _ _ (fun j _ => card_image_le)).trans
        rw [card_range]
        exact Nat.mul_le_mul_left _ (hBags i hi).2
      have product : 0 < q * (w + 1) := Nat.mul_pos positive (Nat.succ_pos _)
      change (copiedVertices q (B.bag i)).card ≤ q * (w + 1) - 1 + 1
      omega
  · intro v hv
    obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hv
    obtain ⟨x, hOriginal, eq⟩ := mem_image.mp hx
    obtain ⟨i, hi, hb⟩ := hVertices x hOriginal
    exact ⟨i, hi, mem_biUnion.mpr ⟨j, hj, mem_image.mpr ⟨x, hb, eq⟩⟩⟩
  · intro e he
    obtain ⟨j, hj, hc⟩ := mem_biUnion.mp he
    obtain ⟨original, hOriginal, eq⟩ := mem_image.mp hc
    obtain ⟨i, hi, hA, hB⟩ := hEdges original hOriginal
    rw [← eq]
    exact ⟨i, hi, mem_biUnion.mpr ⟨j, hj, mem_image_of_mem _ hA⟩,
      mem_biUnion.mpr ⟨j, hj, mem_image_of_mem _ hB⟩⟩
  · intro i hi j hj v hv
    obtain ⟨hI, hJ⟩ := mem_inter.mp hv
    obtain ⟨a, ha, hI⟩ := mem_biUnion.mp hI
    obtain ⟨b, _, hJ⟩ := mem_biUnion.mp hJ
    obtain ⟨x, hx, ex⟩ := mem_image.mp hI
    obtain ⟨y, hy, ey⟩ := mem_image.mp hJ
    have same := copy_same_source (ex.trans ey.symm)
    have parent : x ∈ B.bag (B.parent i) := hTree i hi j hj
      (mem_inter.mpr ⟨hx, same ▸ hy⟩)
    exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨x, parent, ex⟩⟩

end CoupledClusters
