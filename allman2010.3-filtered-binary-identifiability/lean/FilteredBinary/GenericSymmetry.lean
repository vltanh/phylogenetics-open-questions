module

public import FilteredBinary.Fiber

@[expose] public section

namespace FilteredBinary

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The unrestricted seven-edge positive binary symmetric model on the same topology. -/
@[ext] structure GenericEdges where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  u : ℝ
  v : ℝ

def ValidGenericEdges (p : GenericEdges) : Prop :=
  0 < p.a ∧ p.a < 1 ∧ 0 < p.b ∧ p.b < 1 ∧ 0 < p.c ∧ p.c < 1 ∧
  0 < p.d ∧ p.d < 1 ∧ 0 < p.e ∧ p.e < 1 ∧
  0 < p.u ∧ p.u < 1 ∧ 0 < p.v ∧ p.v < 1

def genericMass (p : GenericEdges) (i j k l m : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ h : Bool, transition p.c h k *
    (∑ g : Bool, transition p.u h g * transition p.a g i * transition p.b g j) *
    (∑ f : Bool, transition p.v h f * transition p.d f l * transition p.e f m)

/-- State-complement pooling is lossless throughout the unrestricted binary model. -/
theorem genericMass_complement (p : GenericEdges) (i j k l m : Bool) :
    genericMass p (!i) (!j) (!k) (!l) (!m) = genericMass p i j k l m := by
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;>
    simp [genericMass, transition, Fintype.sum_bool] <;> ring

def genericPairMass (p : GenericEdges) : Fin 10 → ℝ :=
  ![genericMass p true true false false false,
    genericMass p true false true false false,
    genericMass p true false false true false,
    genericMass p true false false false true,
    genericMass p false true true false false,
    genericMass p false true false true false,
    genericMass p false true false false true,
    genericMass p false false true true false,
    genericMass p false false true false true,
    genericMass p false false false true true]

def genericObservation (p : GenericEdges) (i : Fin 10) : ℝ :=
  genericPairMass p i / ∑ j : Fin 10, genericPairMass p j

def embed (p : Edges) : GenericEdges := ⟨p.a, p.a, p.c, p.d, p.d, p.u, p.v⟩

@[simp] theorem genericMass_embed (p : Edges) (i j k l m : Bool) :
    genericMass (embed p) i j k l m = mass p i j k l m := rfl

@[simp] theorem genericPairMass_embed (p : Edges) :
    genericPairMass (embed p) = pairMass p := rfl

@[simp] theorem genericObservation_embed (p : Edges) :
    genericObservation (embed p) = observation p := rfl

theorem valid_embed {p : Edges} (hp : ValidEdges p) : ValidGenericEdges (embed p) := by
  rcases hp with ⟨ha, ha', hc, hc', hd, hd', hu, hu', hv, hv'⟩
  exact ⟨ha, ha', ha, ha', hc, hc', hd, hd', hd, hd', hu, hu', hv, hv'⟩

theorem transition_strict_pos {z : ℝ} (hz : 0 < z) (hz' : z < 1)
    (i j : Bool) : 0 < transition z i j := by
  exact transition_pos hz hz' i j

theorem genericMass_pos {p : GenericEdges} (hp : ValidGenericEdges p)
    (i j k l m : Bool) : 0 < genericMass p i j k l m := by
  rcases hp with ⟨ha, ha', hb, hb', hc, hc', hd, hd', he, he', hu, hu', hv, hv'⟩
  unfold genericMass
  apply mul_pos (by norm_num)
  apply Finset.sum_pos
  · intro h _
    apply mul_pos
    · apply mul_pos (transition_strict_pos hc hc' h k)
      apply Finset.sum_pos
      · intro g _
        exact mul_pos (mul_pos (transition_strict_pos hu hu' h g)
          (transition_strict_pos ha ha' g i)) (transition_strict_pos hb hb' g j)
      · exact Finset.univ_nonempty
    · apply Finset.sum_pos
      · intro f _
        exact mul_pos (mul_pos (transition_strict_pos hv hv' h f)
          (transition_strict_pos hd hd' f l)) (transition_strict_pos he he' f m)
      · exact Finset.univ_nonempty
  · exact Finset.univ_nonempty

theorem genericPairMass_pos {p : GenericEdges} (hp : ValidGenericEdges p)
    (i : Fin 10) : 0 < genericPairMass p i := by
  fin_cases i <;> dsimp [genericPairMass] <;> exact genericMass_pos hp _ _ _ _ _

theorem genericTotal_pos {p : GenericEdges} (hp : ValidGenericEdges p) :
    0 < ∑ j : Fin 10, genericPairMass p j :=
  Finset.sum_pos (fun i _ => genericPairMass_pos hp i) Finset.univ_nonempty

/-- An observable contrast detects left-cherry equality throughout the full positive model. -/
theorem left_cherry_contrast (p : GenericEdges) :
    genericPairMass p 2 + genericPairMass p 3 -
      (genericPairMass p 5 + genericPairMass p 6) =
        p.c * p.u * (p.a - p.b) * (p.d * p.e - 1) / 8 := by
  simp [genericPairMass, genericMass, transition, Fintype.sum_bool]
  ring

/-- The analogous contrast detects right-cherry equality. -/
theorem right_cherry_contrast (p : GenericEdges) :
    genericPairMass p 2 + genericPairMass p 5 -
      (genericPairMass p 3 + genericPairMass p 6) =
        p.c * p.v * (p.d - p.e) * (p.a * p.b - 1) / 8 := by
  simp [genericPairMass, genericMass, transition, Fintype.sum_bool]
  ring

theorem left_cherry_identified {p : GenericEdges} (hp : ValidGenericEdges p) :
    genericObservation p 2 + genericObservation p 3 =
      genericObservation p 5 + genericObservation p 6 ↔ p.a = p.b := by
  have ht : (∑ j : Fin 10, genericPairMass p j) ≠ 0 := ne_of_gt (genericTotal_pos hp)
  rcases hp with ⟨ha, ha', hb, hb', hc, hc', hd, hd', he, he', hu, hu', hv, hv'⟩
  have hde : p.d * p.e < 1 := by
    calc p.d * p.e < p.d * 1 := mul_lt_mul_of_pos_left he' hd
         _ < 1 := by simpa using hd'
  have hde' : p.d * p.e - 1 ≠ 0 := ne_of_lt (sub_neg.mpr hde)
  simp only [genericObservation, ← add_div, div_left_inj₀ ht]
  rw [← sub_eq_zero, left_cherry_contrast]
  simp [div_eq_zero_iff, mul_eq_zero, ne_of_gt hc, ne_of_gt hu, hde', sub_eq_zero]

theorem right_cherry_identified {p : GenericEdges} (hp : ValidGenericEdges p) :
    genericObservation p 2 + genericObservation p 5 =
      genericObservation p 3 + genericObservation p 6 ↔ p.d = p.e := by
  have ht : (∑ j : Fin 10, genericPairMass p j) ≠ 0 := ne_of_gt (genericTotal_pos hp)
  rcases hp with ⟨ha, ha', hb, hb', hc, hc', hd, hd', he, he', hu, hu', hv, hv'⟩
  have hab : p.a * p.b < 1 := by
    calc p.a * p.b < p.a * 1 := mul_lt_mul_of_pos_left hb' ha
         _ < 1 := by simpa using ha'
  have hab' : p.a * p.b - 1 ≠ 0 := ne_of_lt (sub_neg.mpr hab)
  simp only [genericObservation, ← add_div, div_left_inj₀ ht]
  rw [← sub_eq_zero, right_cherry_contrast]
  simp [div_eq_zero_iff, mul_eq_zero, ne_of_gt hc, ne_of_gt hv, hab', sub_eq_zero]

/-- Equal observations have the same cherry-equality stratum; this permits a global fiber
classification by computing separately within the three symmetry strata. -/
theorem symmetry_preserved {p q : GenericEdges}
    (hp : ValidGenericEdges p) (hq : ValidGenericEdges q)
    (hobs : genericObservation p = genericObservation q) :
    (p.a = p.b ↔ q.a = q.b) ∧ (p.d = p.e ↔ q.d = q.e) := by
  constructor
  · rw [← left_cherry_identified hp, ← left_cherry_identified hq, hobs]
  · rw [← right_cherry_identified hp, ← right_cherry_identified hq, hobs]

/-- A full-model parameter with both equal cherries is exactly an embedded parameter. -/
theorem eq_embed_of_equal_cherries (p : GenericEdges)
    (hl : p.a = p.b) (hr : p.d = p.e) :
    p = embed ⟨p.a, p.c, p.d, p.u, p.v⟩ := by
  ext <;> simp [embed, hl, hr]

/-- No positive full-model preimage of a double-equal observation leaves that stratum. -/
theorem preimage_double_equal {p : GenericEdges} {q : Edges}
    (hp : ValidGenericEdges p) (hq : ValidEdges q)
    (hobs : genericObservation p = observation q) :
    p = embed ⟨p.a, p.c, p.d, p.u, p.v⟩ := by
  have hs := symmetry_preserved hp (valid_embed hq) hobs
  apply eq_embed_of_equal_cherries p
  · exact hs.1.mpr rfl
  · exact hs.2.mpr rfl

/-- Complete fiber against all positive seven-edge competitors on the known topology. -/
theorem generic_exact_fiber (q : Edges) (hq : ValidEdges q)
    (p : GenericEdges) (hp : ValidGenericEdges p) :
    genericObservation p = observation q ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY (coordinates q) z ∧
        Admissible (fiber (coordinates q) z) ∧
        p = embed (realize (fiber (coordinates q) z)) := by
  have hcq := coordinates_admissible q hq
  constructor
  · intro hobs
    let e : Edges := ⟨p.a,p.c,p.d,p.u,p.v⟩
    have he : ValidEdges e := by
      rcases hp with ⟨ha,ha1,hb,hb1,hc,hc1,hd,hd1,he,he1,hu,hu1,hv,hv1⟩
      exact ⟨ha,ha1,hc,hc1,hd,hd1,hu,hu1,hv,hv1⟩
    have hemb : p = embed e := preimage_double_equal hp hq hobs
    have heobs : observation e = observation q := by
      calc
        observation e = genericObservation p := (congrArg genericObservation hemb).symm
        _ = observation q := hobs
    have hce := coordinates_admissible e he
    have hco : coordinateObservation (coordinates e) = coordinateObservation (coordinates q) := by
      funext i
      rw [← observation_formula e i, ← observation_formula q i]
      exact congrFun heobs i
    obtain ⟨z,hz,hw,hf⟩ := (exact_fiber (coordinates q) (coordinates e) hcq hce).1 hco
    refine ⟨z,hz,hw,?_,?_⟩
    · rw [← hf]
      exact hce
    · calc
        p = embed e := hemb
        _ = embed (realize (coordinates e)) := congrArg embed (realize_coordinates e he).symm
        _ = embed (realize (fiber (coordinates q) z)) := by rw [hf]
  · rintro ⟨z,hz,hw,hf,rfl⟩
    rw [genericObservation_embed]
    funext i
    rw [observation_formula, coordinates_realize _ hf,
      congrFun (observation_fiber (coordinates q) hcq z hz hw) i, observation_formula]

end
end FilteredBinary
