import TwoSiteVertices.Completeness

namespace TwoSiteVertices

variable {I : Type*}

theorem corner_mask_injective {p : I → ℝ} {L t : ℝ}
    (hp : interiorLevels p L) (ht : 0 < t ∧ t < L) :
    Function.Injective (corner p L t) := by
  intro s r h
  funext i
  have hi := congrArg (fun z : Point I => z.2 i) h
  have hgap := lower_lt_upper (hp i) ht
  cases hs : s i <;> cases hr : r i <;> simp only [hs, hr]
  all_goals simp only [corner, hs, hr, Bool.false_eq_true, ↓reduceIte] at hi
  all_goals first | rfl | (exfalso; linarith)

theorem hinge_vertex_injective {p : I → ℝ} {L : ℝ}
    (hp : interiorLevels p L) (hs : separatedLevels p L) :
    Function.Injective (hingeVertex p L) := by
  rintro ⟨i, s⟩ ⟨j, r⟩ he
  have ht := congrArg Prod.fst he
  change hingeTime p L i s = hingeTime p L j r at ht
  have hij : i = j := by
    by_contra hij
    obtain ⟨hneq, hsum⟩ := hs i j hij
    cases hsi : s i <;> cases hrj : r j <;>
      simp only [hingeTime, hsi, hrj, Bool.false_eq_true, ↓reduceIte] at ht
    all_goals first | (exact hneq (by linarith)) | (exact hsum (by linarith))
  subst j
  have he' : corner p L (hingeTime p L i s) s =
      corner p L (hingeTime p L i s) r := by
    change corner p L (hingeTime p L i s) s = corner p L (hingeTime p L i r) r at he
    rwa [← ht] at he
  exact Prod.ext rfl (corner_mask_injective hp (hinge_time_interior hp i s) he')

lemma lower_tip_not_hinge_image [Fintype I] {p : I → ℝ} {L : ℝ}
    (hp : interiorLevels p L) :
    lowerTip ∉ Finset.univ.image (hingeVertex p L) := by
  classical
  rintro h
  obtain ⟨⟨i, s⟩, _, he⟩ := Finset.mem_image.mp h
  have ht := (hinge_time_interior hp i s).1
  have he' := congrArg Prod.fst he
  change hingeTime p L i s = 0 at he'
  linarith

lemma upper_tip_not_hinge_image [Fintype I] {p : I → ℝ} {L : ℝ}
    (hp : interiorLevels p L) :
    upperTip p L ∉ Finset.univ.image (hingeVertex p L) := by
  classical
  rintro h
  obtain ⟨⟨i, s⟩, _, he⟩ := Finset.mem_image.mp h
  have ht := (hinge_time_interior hp i s).2
  have he' := congrArg Prod.fst he
  change hingeTime p L i s = L at he'
  linarith

theorem vertex_count_image [Fintype I] {p : I → ℝ} {L : ℝ}
    (hL : 0 < L) (hp : interiorLevels p L) :
    (vertexList p L).card = (Finset.univ.image (hingeVertex p L)).card + 2 := by
  classical
  have hneq : (lowerTip : Point I) ≠ upperTip p L := by
    intro he
    have := congrArg Prod.fst he
    change 0 = L at this
    linarith
  have hlo : lowerTip ∉ insert (upperTip p L) (Finset.univ.image (hingeVertex p L)) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hneq, lower_tip_not_hinge_image hp⟩
  unfold vertexList
  rw [Finset.card_insert_of_notMem hlo,
    Finset.card_insert_of_notMem (upper_tip_not_hinge_image hp)]
  omega

/-- Sharp output bound for all two-site samples, including repeated interior
levels, complementary pairs, and an empty set of interior coordinates. -/
theorem vertex_count_bound [Fintype I] {p : I → ℝ} {L : ℝ}
    (hL : 0 < L) (hp : interiorLevels p L) :
    (vertexList p L).card ≤ Fintype.card I * 2 ^ Fintype.card I + 2 := by
  classical
  rw [vertex_count_image hL hp]
  have h := Finset.card_image_le (s := (Finset.univ : Finset (I × (I → Bool))))
    (f := hingeVertex p L)
  simpa using Nat.add_le_add_right h 2

/-- Distinct, noncomplementary interior levels attain the sharp bound.
One coordinate equal to `L / 2` is harmless. -/
theorem vertex_count_separated [Fintype I] {p : I → ℝ} {L : ℝ}
    (hL : 0 < L) (hp : interiorLevels p L) (hs : separatedLevels p L) :
    (vertexList p L).card = Fintype.card I * 2 ^ Fintype.card I + 2 := by
  classical
  rw [vertex_count_image hL hp,
    Finset.card_image_of_injective Finset.univ (hinge_vertex_injective hp hs)]
  simp

/-- Every repeated or complementary pair creates an actual collision of
hinge certificates; hence the genericity condition is necessary as well. -/
theorem vertex_count_maximal_iff [Fintype I] {p : I → ℝ} {L : ℝ}
    (hL : 0 < L) (hp : interiorLevels p L) :
    (vertexList p L).card = Fintype.card I * 2 ^ Fintype.card I + 2 ↔
      separatedLevels p L := by
  classical
  constructor
  · intro hcard
    rw [vertex_count_image hL hp] at hcard
    have hu : (Finset.univ : Finset (I × (I → Bool))).card =
        Fintype.card I * 2 ^ Fintype.card I := by simp
    have him : (Finset.univ.image (hingeVertex p L)).card =
        (Finset.univ : Finset (I × (I → Bool))).card := by omega
    have hinj : Function.Injective (hingeVertex p L) := by
      intro q r he
      exact (Finset.card_image_iff.mp him) (Finset.mem_univ q) (Finset.mem_univ r) he
    intro i j hij
    constructor
    · intro heq
      have hv : hingeVertex p L (i, fun _ => true) =
          hingeVertex p L (j, fun _ => true) := by
        simp only [hingeVertex, hingeTime, ↓reduceIte, heq]
      exact hij (congrArg Prod.fst (hinj hv))
    · intro hsum
      let s : I → Bool := fun k => decide (k = i)
      have hsi : s i = true := by simp [s]
      have hsj : s j = false := by simp [s, Ne.symm hij]
      have ht : hingeTime p L i s = hingeTime p L j s := by
        simp only [hingeTime, hsi, hsj, Bool.false_eq_true, ↓reduceIte]
        linarith
      have hv : hingeVertex p L (i, s) = hingeVertex p L (j, s) := by
        simp only [hingeVertex, ht]
      exact hij (congrArg Prod.fst (hinj hv))
  · exact vertex_count_separated hL hp

/-- When every middle coordinate is the midpoint, the set is the bipyramid
over a cube. Nonemptiness excludes the degenerate one-dimensional interval. -/
theorem vertex_count_midpoint [Fintype I] [Nonempty I] {L : ℝ} (hL : 0 < L) :
    (vertexList (fun _ : I => L / 2) L).card = 2 ^ Fintype.card I + 2 := by
  classical
  let p : I → ℝ := fun _ => L / 2
  have hp : interiorLevels p L := fun _ => ⟨by dsimp [p]; linarith,
    by dsimp [p]; linarith⟩
  have ht : 0 < L / 2 ∧ L / 2 < L := ⟨by linarith, by linarith⟩
  have himage : Finset.univ.image (hingeVertex p L) =
      Finset.univ.image (corner p L (L / 2)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩
      have htime : hingeTime p L i s = L / 2 := by
        cases hs : s i <;> simp [hingeTime, p, hs] <;> ring
      simp [hingeVertex, htime]
    · intro hz
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i⟩ := ‹Nonempty I›
      refine Finset.mem_image.mpr ⟨(i, s), Finset.mem_univ _, ?_⟩
      have htime : hingeTime p L i s = L / 2 := by
        cases hs : s i <;> simp [hingeTime, p, hs] <;> ring
      simp [hingeVertex, htime]
  change (vertexList p L).card = _
  rw [vertex_count_image hL hp, himage,
    Finset.card_image_of_injective Finset.univ (corner_mask_injective hp ht)]
  simp

end TwoSiteVertices
