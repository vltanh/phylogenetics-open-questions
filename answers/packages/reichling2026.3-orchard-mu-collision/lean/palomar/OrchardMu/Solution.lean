module
public import OrchardMu.Defs
import all OrchardMu.Defs
public noncomputable section

open OrchardMu Finset

namespace OrchardMuChallenge

theorem valid_network_pair :
    semiBinaryStackFree left ∧ semiBinaryStackFree right := by
  constructor <;> refine ⟨?_, ?_, ?_, 0, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem left_complete : Complete left leftCertificate := by
  let g1 := suppress (suppress ⟨left.vertices, left.arcs.erase (6, 15)⟩ 6) 15
  refine Complete.step (h := g1) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      15, 6, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g2 := suppress (suppress ⟨g1.vertices, g1.arcs.erase (7, 17)⟩ 7) 17
  refine Complete.step (h := g2) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      17, 7, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g3 := suppress (suppress ⟨g2.vertices, g2.arcs.erase (13, 16)⟩ 13) 16
  refine Complete.step (h := g3) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      16, 13, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g4 := suppress (suppress ⟨g3.vertices, g3.arcs.erase (14, 17)⟩ 14) 17
  refine Complete.step (h := g4) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      17, 14, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g5 := suppress (suppress ⟨g4.vertices, g4.arcs.erase (5, 11)⟩ 5) 11
  refine Complete.step (h := g5) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      11, 5, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g6 := suppress (suppress ⟨g5.vertices, g5.arcs.erase (10, 12)⟩ 10) 12
  refine Complete.step (h := g6) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      12, 10, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g7 := suppress (suppress ⟨g6.vertices, g6.arcs.erase (8, 11)⟩ 8) 11
  refine Complete.step (h := g7) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      11, 8, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g8 := suppress (eraseVertex g7 22) 3
  refine Complete.step (h := g8) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      3, 3, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  let g9 := suppress (eraseVertex g8 20) 1
  refine Complete.step (h := g9) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      1, 1, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  let g10 := suppress (eraseVertex g9 18) 9
  refine Complete.step (h := g10) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      9, 9, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  let g11 := suppress (eraseVertex g10 24) 4
  refine Complete.step (h := g11) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      4, 4, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  let g12 := suppress (eraseVertex g11 19) 2
  refine Complete.step (h := g12) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      2, 2, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  let g13 := suppress (eraseVertex g12 21) 0
  refine Complete.step (h := g13) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      0, 0, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  exact Complete.single ⟨23, by decide, by decide, by decide⟩

private theorem right_complete : Complete right rightCertificate := by
  let g1 := suppress (suppress ⟨right.vertices, right.arcs.erase (7, 17)⟩ 7) 17
  refine Complete.step (h := g1) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      17, 7, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g2 := suppress (suppress ⟨g1.vertices, g1.arcs.erase (6, 15)⟩ 6) 15
  refine Complete.step (h := g2) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      15, 6, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g3 := suppress (suppress ⟨g2.vertices, g2.arcs.erase (14, 16)⟩ 14) 16
  refine Complete.step (h := g3) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      16, 14, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g4 := suppress (suppress ⟨g3.vertices, g3.arcs.erase (13, 15)⟩ 13) 15
  refine Complete.step (h := g4) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      15, 13, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g5 := suppress (suppress ⟨g4.vertices, g4.arcs.erase (5, 12)⟩ 5) 12
  refine Complete.step (h := g5) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      12, 5, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g6 := suppress (suppress ⟨g5.vertices, g5.arcs.erase (9, 11)⟩ 9) 11
  refine Complete.step (h := g6) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      11, 9, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g7 := suppress (suppress ⟨g6.vertices, g6.arcs.erase (8, 12)⟩ 8) 12
  refine Complete.step (h := g7) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      12, 8, by decide, by decide, Or.inr ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩⟩
  let g8 := suppress (eraseVertex g7 21) 3
  refine Complete.step (h := g8) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      3, 3, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  let g9 := suppress (eraseVertex g8 18) 1
  refine Complete.step (h := g9) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      1, 1, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  let g10 := suppress (eraseVertex g9 20) 10
  refine Complete.step (h := g10) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      10, 10, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  let g11 := suppress (eraseVertex g10 23) 4
  refine Complete.step (h := g11) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      4, 4, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  let g12 := suppress (eraseVertex g11 19) 2
  refine Complete.step (h := g12) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      2, 2, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  let g13 := suppress (eraseVertex g12 22) 0
  refine Complete.step (h := g13) ?_ ?_
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      0, 0, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  exact Complete.single ⟨24, by decide, by decide, by decide⟩

theorem complete_orchard_certificates :
    Complete left leftCertificate ∧ Complete right rightCertificate := by
  exact ⟨left_complete, right_complete⟩

theorem vertexwise_path_counts (v : Fin 25) (i : Fin 7) :
    mu left v.val i = mu right v.val i := by
  have check : ∀ v : Fin 25, ∀ i : Fin 7, mu left v.val i = mu right v.val i := by
    decide +kernel
  exact check v i

theorem distinguish_fixed_leaf_parents :
    ¬ labelIsomorphism left right := by
  rintro ⟨f, hfix, harc⟩
  have hleaf : f (18 : Fin 25) = 18 := hfix 18 (by decide)
  have hp : ((15 : Fin 25).val, (18 : Fin 25).val) ∈ left.arcs := by decide
  have huniq : ∀ u : Fin 25, (u.val, 18) ∈ right.arcs → u = 15 := by decide +kernel
  have h18 : (18 : Fin 25).val = 18 := rfl
  have h15 : (15 : Fin 25).val = 15 := rfl
  have hparent : f (15 : Fin 25) = 15 := huniq _ (by simpa only [hleaf, h18] using (harc 15 18).1 hp)
  let L := Finset.univ.filter (fun u : Fin 25 => (u.val, 15) ∈ left.arcs)
  let R := Finset.univ.filter (fun u : Fin 25 => (u.val, 15) ∈ right.arcs)
  have hcL : L.card = 2 := by decide +kernel
  have hcR : R.card = 3 := by decide +kernel
  have hmap : L.image f = R := by
    ext u
    constructor
    · intro hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      have h := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hparent, h15] using (harc v 15).1 h⟩
    · intro hu
      let v := f.symm u
      have hv : f v = u := f.apply_symm_apply u
      refine Finset.mem_image.mpr ⟨v, ?_, hv⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (harc v 15).2
        (by simpa only [hparent, h15, hv] using (Finset.mem_filter.mp hu).2)⟩
  have hc := Finset.card_image_of_injective L f.injective
  rw [hmap, hcL, hcR] at hc
  omega

end OrchardMuChallenge
