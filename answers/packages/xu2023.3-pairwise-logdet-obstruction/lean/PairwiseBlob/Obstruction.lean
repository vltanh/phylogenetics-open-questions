module

public import PairwiseBlob.Slide
public import PairwiseBlob.Order
public import PairwiseBlob.JC
public import PairwiseBlob.Main

@[expose] public section

namespace PairwiseBlob

theorem oriented_root_paths : ∀ i,
    directed cycleEdges (cycleRootPathsL i) (cycleRootVerticesL i) = true ∧
    directed cycleEdges (cycleRootPathsR i) (cycleRootVerticesR i) = true ∧
    directed triangleEdges (triangleRootPathsL i) (triangleRootVerticesL i) = true ∧
    directed triangleEdges (triangleRootPathsR i) (triangleRootVerticesR i) = true ∧
    directed jointEdges (jointRootPathsL i) (jointRootVerticesL i) = true ∧
    directed jointEdges (jointRootPathsR i) (jointRootVerticesR i) = true := by
  decide +kernel

theorem arms_interior (k u v s γ : ℝ) (hk : interior k) (hu : interior u)
    (hv : interior v) (hs : interior s) (hh : interior γ) :
    interior (armB k u v s γ) ∧ interior (armC k u v s γ) := by
  have prod (x y : ℝ) (hx : interior x) (hy : interior y) : interior (x*y) :=
    ⟨mul_pos hx.1 hy.1, (mul_lt_of_lt_one_right hx.1 hy.2).trans hx.2⟩
  have mix (x y : ℝ) (hx : interior x) (hy : interior y) :
      interior (γ*x+(1-γ)*y) := by
    have hn := sub_pos.mpr hh.2
    exact ⟨add_pos (mul_pos hh.1 hx.1) (mul_pos hn hy.1), by
      linarith [mul_lt_of_lt_one_right hh.1 hx.2, mul_lt_of_lt_one_right hn hy.2]⟩
  simp only [armB, armC, mul_assoc]
  exact ⟨prod _ _ hs (mix _ _ hu (prod _ _ hk hv)),
    prod _ _ hs (mix _ _ (prod _ _ hk hu) hv)⟩

theorem root_factor (k : ℝ) (hk : interior k) :
    ∃ x y : ℝ, interior x ∧ interior y ∧ x*y = k := by
  have hx := Real.sqrt_pos.mpr hk.1
  have he := Real.sq_sqrt hk.1.le
  have h : interior (Real.sqrt k) :=
    ⟨hx, (sq_lt_one_iff₀ hx.le).mp (he.trans_lt hk.2)⟩
  exact ⟨_, _, h, h, by rw [← sq, he]⟩

theorem open_obstruction {O : Type*} (obs : Six → O) (θ : Parameters)
    (h : θ ∈ collisionRegion) :
    ¬∃ dec : O → Prop,
      (dec (obs (triangleKernel (θ 0) (θ 1) (θ 2) (θ 3) (θ 4)
        (θ 5) (θ 6) (θ 7) (θ 8))) ↔ ∃ S, nontrivialBridgeSide (edgeSet triangleEdges) S) ∧
      (∀ L, cycleFit L → (dec (obs L) ↔ ∃ S, nontrivialBridgeSide (edgeSet cycleEdges) S)) := by
  rintro ⟨dec, tri, cyc⟩
  obtain ⟨q,u,hq,hq',_,ha,hb,hc,hd,he,_⟩ := open_region_collision θ h
  have hm : interior (1/2) := by unfold interior; norm_num
  have ht := tri.mpr ⟨_, triangle_graph_certificate.2.2.2.1⟩
  obtain ⟨S, hs⟩ := (cyc _ ⟨q,q,1/2,1/2,1/2,_,_,_,_,⟨hq,hq'⟩,⟨hq,hq'⟩,hm,hm,hm,
    ha,hb,hc,hd,he⟩).mp ht
  exact cycle_graph_certificate.2.2.2.1 S hs

end PairwiseBlob
