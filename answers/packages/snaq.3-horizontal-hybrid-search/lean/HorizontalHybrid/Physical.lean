module

public import HorizontalHybrid.Degree

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

/-- `thm:zero` Each marked input edge has length zero. -/
theorem Proof.physical_hybrid_zero (G : Network) (f : OrdinaryEdge G → ℝ)
    (e : Edge G) (he : e ∈ G.hybrid) : physicalLengths G f e = 0 := by
  simp [physicalLengths,he]

/-- `thm:range` The ordinary coordinates parameterize exactly the constrained vectors. -/
theorem Proof.constrained_vectors (G : Network) (v : Edge G → ℝ) :
    (∃! f, physicalLengths G f = v) ↔ ∀ e ∈ G.hybrid, v e = 0 := by
  constructor
  · rintro ⟨f,rfl,_⟩ e he
    exact Proof.physical_hybrid_zero G f e he
  intro hv
  refine ⟨fun e => v e.val,?_,?_⟩
  · ext e
    by_cases m : e ∈ G.hybrid
    · exact (Proof.physical_hybrid_zero G _ e m).trans (hv _ m).symm
    simp [physicalLengths,m]
  rintro f h
  ext ⟨e,m⟩
  simpa [physicalLengths,m] using congrFun h e

/-- `thm:dimension` The marked edges remove two length coordinates per event. -/
theorem Proof.network_dimension (G : Network) (hG : IsSimpleBinaryCactus G) :
    G.edges = Fintype.card (OrdinaryEdge G) +
      2 * (G.hybrid.image (fun e => (G.endpoint e).2)).card := by
  let H := G.hybrid.image (fun e => (G.endpoint e).2)
  have u : Set.MapsTo (fun e => (G.endpoint e).2) (↑G.hybrid) (↑H) :=
    fun _ b => mem_image_of_mem _ b
  have count : G.hybrid.card = 2 * H.card := by
    rw [card_eq_sum_card_fiberwise u]
    calc
      _ = ∑ _ ∈ H, 2 := by
        refine sum_congr rfl ?_
        intro y p
        have a : event G y := mem_image.mp p
        have d := hG.mark_count a
        rw [← d]
        congr 1
        ext e
        simp
      _ = _ := by simp [mul_comm]
  change G.edges = _ + 2 * H.card
  unfold OrdinaryEdge
  rw [← count,Fintype.card_subtype]
  have h := card_filter_add_card_filter_not (s := univ) (fun e => e ∈ G.hybrid)
  have w : univ.filter (fun e => e ∈ G.hybrid) = G.hybrid := by ext e;simp
  rw [w,card_univ,Fintype.card_fin] at h
  exact (add_comm _ _).trans h |>.symm

/-- `thm:count` The two physical grids count all independent coordinate assignments. -/
theorem Proof.physical_grid_counts (m r s b : ℕ) :
    Fintype.card ((Fin m → Fin s) × (Fin r → Fin b)) = s ^ m * b ^ r ∧
    Fintype.card ((Fin (m + 2 * r) → Fin s) × (Fin r → Fin b)) =
      s ^ (m + 2 * r) * b ^ r := by
  simp

end
end HorizontalHybrid
