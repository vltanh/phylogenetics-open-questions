import NegativePauplin.Main

/-! Literal split geometry and the bridge to the published right-inverse formula. -/
namespace NegativePauplin
open scoped BigOperators Matrix

 theorem endpoints_distinct {m : ℕ} (e : Coord m) : (edgeEnds e).1 ≠ (edgeEnds e).2 := by
  rcases e with k | (i | (i | (i | p)))
  · fin_cases k <;> simp [edgeEnds]
  · simp [edgeEnds]
  · simp [edgeEnds]
  · simp [edgeEnds]
  · simpa [edgeEnds] using ne_of_lt p.2

 theorem ascending_pair_match {m : ℕ} (p q : LeafPair m) :
    ((q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) ∨
      (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1)) ↔ q = p := by
  constructor
  · intro h
    rcases h with h | h
    · apply Subtype.ext
      exact Prod.ext h.1 h.2
    · have hq := q.2
      rw [h.1, h.2] at hq
      exact False.elim (not_lt_of_ge (le_of_lt p.2) hq)
  · intro h
    subst q
    exact Or.inl ⟨rfl, rfl⟩

 theorem match_core {m : ℕ} (e : Coord m) (k : Fin 3) :
    edgeMatches e (edgeEnds (core k)).1 (edgeEnds (core k)).2 ↔ e = core k := by
  fin_cases k <;> rcases e with h | (i | (i | (i | p)))
  all_goals try fin_cases h
  all_goals simp [edgeMatches, edgeEnds, core]

 theorem match_stem {m : ℕ} (e : Coord m) (i : Fin m) :
    edgeMatches e (Sum.inl 0) (Sum.inr i) ↔ e = stem i := by
  rcases e with h | (j | (j | (j | p)))
  · fin_cases h <;> simp [edgeMatches, edgeEnds, stem]
  · simp [edgeMatches, edgeEnds, stem]
  · simp [edgeMatches, edgeEnds, stem]
  · simp [edgeMatches, edgeEnds, stem]
  · simp [edgeMatches, edgeEnds, stem]

 theorem match_left {m : ℕ} (e : Coord m) (i : Fin m) :
    edgeMatches e (Sum.inl 1) (Sum.inr i) ↔ e = left i := by
  rcases e with h | (j | (j | (j | p)))
  · fin_cases h <;> simp [edgeMatches, edgeEnds, left]
  · simp [edgeMatches, edgeEnds, left]
  · simp [edgeMatches, edgeEnds, left]
  · simp [edgeMatches, edgeEnds, left]
  · simp [edgeMatches, edgeEnds, left]

 theorem match_right {m : ℕ} (e : Coord m) (i : Fin m) :
    edgeMatches e (Sum.inl 2) (Sum.inr i) ↔ e = right i := by
  rcases e with h | (j | (j | (j | p)))
  · fin_cases h <;> simp [edgeMatches, edgeEnds, right]
  · simp [edgeMatches, edgeEnds, right]
  · simp [edgeMatches, edgeEnds, right]
  · simp [edgeMatches, edgeEnds, right]
  · simp [edgeMatches, edgeEnds, right]

 theorem match_pair {m : ℕ} (e : Coord m) (p : LeafPair m) :
    edgeMatches e (Sum.inr p.1.1) (Sum.inr p.1.2) ↔ e = pair p := by
  rcases e with h | (i | (i | (i | q)))
  · fin_cases h <;> simp [edgeMatches, edgeEnds, pair]
  · simp [edgeMatches, edgeEnds, pair]
  · simp [edgeMatches, edgeEnds, pair]
  · simp [edgeMatches, edgeEnds, pair]
  · simpa [edgeMatches, edgeEnds, pair] using ascending_pair_match p q

 theorem matches_endpoints_iff {m : ℕ} (e e' : Coord m) :
    edgeMatches e (edgeEnds e').1 (edgeEnds e').2 ↔ e = e' := by
  rcases e' with k | (i | (i | (i | p)))
  · exact match_core e k
  · exact match_stem e i
  · exact match_left e i
  · exact match_right e i
  · exact match_pair e p

/-- Every non-loop pair of literal taxa has a coordinate. -/
theorem every_distinct_pair {m : ℕ} (x y : Taxon m) (hxy : x ≠ y) :
    ∃ e : Coord m, edgeMatches e x y := by
  rcases x with x | i <;> rcases y with y | j
  · fin_cases x <;> fin_cases y
    all_goals try contradiction
    all_goals first
      | (refine ⟨core 0, ?_⟩; simp [edgeMatches, edgeEnds, core]; done)
      | (refine ⟨core 1, ?_⟩; simp [edgeMatches, edgeEnds, core]; done)
      | (refine ⟨core 2, ?_⟩; simp [edgeMatches, edgeEnds, core]; done)
  · fin_cases x
    · exact ⟨stem j, by simp [edgeMatches, edgeEnds, stem]⟩
    · exact ⟨left j, by simp [edgeMatches, edgeEnds, left]⟩
    · exact ⟨right j, by simp [edgeMatches, edgeEnds, right]⟩
  · fin_cases y
    · exact ⟨stem i, by simp [edgeMatches, edgeEnds, stem]⟩
    · exact ⟨left i, by simp [edgeMatches, edgeEnds, left]⟩
    · exact ⟨right i, by simp [edgeMatches, edgeEnds, right]⟩
  · have hij : i ≠ j := by intro h; apply hxy; simp [h]
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨pair ⟨(i,j),h⟩, by simp [edgeMatches, edgeEnds, pair]⟩
    · exact ⟨pair ⟨(j,i),h⟩, by simp [edgeMatches, edgeEnds, pair]⟩

/-- The literal coordinate list has the full unordered-pair dimension. -/
theorem coordinate_count (m : ℕ) : Fintype.card (Coord m) = (m + 3).choose 2 := by
  classical
  let f : Coord m → {A : Finset (Taxon m) // A.card = 2} := fun e =>
    ⟨{(edgeEnds e).1, (edgeEnds e).2}, by simp [endpoints_distinct e]⟩
  have hinj : Function.Injective f := by
    intro e e' h
    have hs := congrArg Subtype.val h
    have hset := congrArg (fun A : Finset (Taxon m) => (A : Set (Taxon m))) hs
    simp only [f, Finset.coe_pair] at hset
    exact (matches_endpoints_iff e e').mp (Set.pair_eq_pair_iff.mp hset)
  have hsurj : Function.Surjective f := by
    intro A
    rcases Finset.card_eq_two.mp A.2 with ⟨x,y,hxy,hA⟩
    rcases every_distinct_pair x y hxy with ⟨e,he⟩
    refine ⟨e, ?_⟩
    apply Subtype.ext
    change {(edgeEnds e).1, (edgeEnds e).2} = A.1
    rw [hA]
    rcases he with he | he
    · rw [he.1, he.2]
    · rw [he.1, he.2, Finset.pair_comm]
  calc
    Fintype.card (Coord m) = Fintype.card {A : Finset (Taxon m) // A.card = 2} :=
      Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
    _ = (Finset.univ.powersetCard 2 : Finset (Finset (Taxon m))).card :=
      Fintype.card_of_subtype _ (by intro A; simp)
    _ = (m + 3).choose 2 := by simp [Taxon, Nat.add_comm]

/-- The literal chosen sides define proper splits; no empty or universal side is admitted. -/
theorem rowSide_proper {m : ℕ} (r : Coord m) :
    (rowSide r).Nonempty ∧ rowSide r ≠ Finset.univ := by
  rcases r with k | (i | (i | (i | p)))
  · fin_cases k
    · refine ⟨by simp [rowSide], ?_⟩
      intro h
      change rowSide (m := m) (Sum.inl 0) = Finset.univ at h
      have hx : (Sum.inl 1 : Taxon m) ∈ rowSide (Sum.inl 0) := by rw [h]; simp
      simpa [rowSide] using hx
    · refine ⟨by simp [rowSide], ?_⟩
      intro h
      change rowSide (m := m) (Sum.inl 1) = Finset.univ at h
      have hx : (Sum.inl 0 : Taxon m) ∈ rowSide (Sum.inl 1) := by rw [h]; simp
      simpa [rowSide] using hx
    · refine ⟨by simp [rowSide], ?_⟩
      intro h
      change rowSide (m := m) (Sum.inl 2) = Finset.univ at h
      have hx : (Sum.inl 0 : Taxon m) ∈ rowSide (Sum.inl 2) := by rw [h]; simp
      simpa [rowSide] using hx
  all_goals refine ⟨by simp [rowSide], ?_⟩
  all_goals intro h
  all_goals have h' := congrArg (fun A : Finset (Taxon m) => (Sum.inl 0 : Taxon m) ∈ A) h
  all_goals simpa [rowSide] using h'

 theorem literal_singleton {m : ℕ} (w : Weight m) (x : Taxon m) :
    literalCut w {x} = literalDegree w x := by
  unfold literalCut literalDegree
  apply Finset.sum_congr rfl
  intro e he
  have hne := endpoints_distinct e
  by_cases h1 : (edgeEnds e).1 = x <;> by_cases h2 : (edgeEnds e).2 = x <;>
    simp_all [literalCoeff, incident]

 theorem literal_pair {m : ℕ} (w : Weight m) (x y : Taxon m) (hxy : x ≠ y)
    (e0 : Coord m) (he : ∀ e, edgeMatches e x y ↔ e = e0) :
    literalCut w {x,y} = literalDegree w x + literalDegree w y - 2 * w e0 := by
  classical
  have hcol : ∀ e,
      literalCoeff {x,y} e * w e =
        (if incident e x then w e else 0) + (if incident e y then w e else 0) -
        2 * (if e = e0 then w e else 0) := by
    intro e
    simp only [← he e]
    have huv := endpoints_distinct e
    by_cases hux : (edgeEnds e).1 = x <;> by_cases huy : (edgeEnds e).1 = y <;>
      by_cases hvx : (edgeEnds e).2 = x <;> by_cases hvy : (edgeEnds e).2 = y <;>
      simp_all [literalCoeff, incident, edgeMatches] <;> ring
  unfold literalCut
  simp_rw [hcol]
  simp [literalDegree, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

@[simp] theorem literal_degree_a {m : ℕ} (w : Weight m) :
    literalDegree w (Sum.inl 0) = degA w := by
  simp [literalDegree, incident, edgeEnds, degA, Fintype.sum_sum_type,
    Fin.sum_univ_succ, core, stem, left, right, pair] <;> ring
@[simp] theorem literal_degree_b {m : ℕ} (w : Weight m) :
    literalDegree w (Sum.inl 1) = degB w := by
  simp [literalDegree, incident, edgeEnds, degB, Fintype.sum_sum_type,
    Fin.sum_univ_succ, core, stem, left, right, pair] <;> ring
@[simp] theorem literal_degree_c {m : ℕ} (w : Weight m) :
    literalDegree w (Sum.inl 2) = degC w := by
  simp [literalDegree, incident, edgeEnds, degC, Fintype.sum_sum_type,
    Fin.sum_univ_succ, core, stem, left, right, pair] <;> ring
@[simp] theorem literal_degree_leaf {m : ℕ} (w : Weight m) (i : Fin m) :
    literalDegree w (Sum.inr i) = degLeaf w i := by
  simp [literalDegree, incident, edgeEnds, degLeaf, incidentPair,
    Fintype.sum_sum_type, Fin.sum_univ_succ, core, stem, left, right, pair] <;> ring

/-- The algebraic map is exactly multiplication by the literal 0--1 cut matrix. -/
theorem actualMatrix_mulVec {m : ℕ} (w : Weight m) : actualMatrix m *ᵥ w = cutMap w := by
  funext r
  change literalCut w (rowSide r) = cutMap w r
  rcases r with k | (i | (i | (i | p)))
  · fin_cases k <;> simp [rowSide, cutMap, literal_singleton]
  · simp [rowSide, cutMap, literal_singleton]
  · rw [show rowSide (Sum.inr (Sum.inr (Sum.inl i))) = {Sum.inl 1, Sum.inr i} from rfl]
    rw [literal_pair w _ _ (by simp) (left i) (fun e => match_left e i)]
    simp [cutMap]
  · rw [show rowSide (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =
        {Sum.inl 2, Sum.inr i} from rfl]
    rw [literal_pair w _ _ (by simp) (right i) (fun e => match_right e i)]
    simp [cutMap]
  · rw [show rowSide (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) =
        {Sum.inr p.1.1, Sum.inr p.1.2} from rfl]
    rw [literal_pair w _ _ (by simpa using ne_of_lt p.2) (pair p) (fun e => match_pair e p)]
    simp [cutMap]

/-- Theorem 2.2, expressed for the actual cut matrix rather than an abstract surrogate. -/
theorem actualMatrix_isUnit (m : ℕ) : IsUnit (actualMatrix m) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro w w' h
  apply (cutMap_bijective m).1
  simpa only [actualMatrix_mulVec] using h

theorem actual_rows_independent (m : ℕ) :
    LinearIndependent ℝ (actualMatrix m).row := by
  exact Matrix.linearIndependent_row_iff_isUnit.mpr (actualMatrix_isUnit m)

theorem actual_right_inverse_exists (m : ℕ) :
    ∃ R : Matrix (Coord m) (Coord m) ℝ, actualMatrix m * R = 1 := by
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mp
  exact Matrix.mulVec_surjective_iff_isUnit.mpr (actualMatrix_isUnit m)

/-- Any actual right inverse has the displayed row-sum vector. -/
theorem actual_right_inverse_rows {m : ℕ} (R : Matrix (Coord m) (Coord m) ℝ)
    (hR : actualMatrix m * R = 1) :
    R *ᵥ (fun _ => (1 : ℝ)) = witness m := by
  apply unique_unit_solution
  rw [← actualMatrix_mulVec, Matrix.mulVec_mulVec, hR]
  simp

 theorem literalCoeff_compl {m : ℕ} (A : Finset (Taxon m)) (e : Coord m) :
    literalCoeff Aᶜ e = literalCoeff A e := by
  by_cases h1 : (edgeEnds e).1 ∈ A <;> by_cases h2 : (edgeEnds e).2 ∈ A <;>
    simp [literalCoeff, h1, h2]

/-- Distinct row labels define distinct splits, including identification by complementation. -/
theorem row_splits_distinct {m : ℕ} (r s : Coord m)
    (h : rowSide r = rowSide s ∨ rowSide r = (rowSide s)ᶜ) : r = s := by
  classical
  by_contra hrs
  let z : Weight m := fun x => if x = r then 1 else 0
  let w := reconstruct z
  have hrows : (actualMatrix m *ᵥ w) r = (actualMatrix m *ᵥ w) s := by
    change literalCut w (rowSide r) = literalCut w (rowSide s)
    rcases h with h | h
    · rw [h]
    · rw [h]
      simp only [literalCut, literalCoeff_compl]
  rw [actualMatrix_mulVec, show cutMap w = z from cutMap_reconstruct z] at hrows
  simp [z, Ne.symm hrs] at hrows

/-- Only ac,bc and the c-leaf coordinates are incident with c. -/
theorem literal_gamma_reduced {m : ℕ} (w : Weight m) (r : Coord m) :
    literalGammaAtC w r =
      (actualMatrix m r (core 1) * w (core 1) +
       actualMatrix m r (core 2) * w (core 2) +
       ∑ i, actualMatrix m r (right i) * w (right i)) / 2 := by
  simp [literalGammaAtC, incident, edgeEnds, Fintype.sum_sum_type,
    Fin.sum_univ_succ, core, right]

/-- Extracting the c-column from literal edge incidences gives exactly the stated coefficients. -/
theorem literal_gamma_at_c {m : ℕ} (w : Weight m) (r : Coord m) :
    literalGammaAtC w r = gammaAtC w r := by
  classical
  have hneSum (i : Fin m) :
      (∑ j : Fin m, if j = i then 0 else w (right j)) =
        (∑ j : Fin m, w (right j)) - w (right i) := by
    have ht : ∀ j : Fin m, (if j = i then 0 else w (right j)) =
        w (right j) - (if j = i then w (right j) else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [ht]
    simp [Finset.sum_sub_distrib]
  have htwoSum (p : LeafPair m) :
      (∑ j : Fin m, if j = p.1.1 ∨ j = p.1.2 then w (right j) else 0) =
        w (right p.1.1) + w (right p.1.2) := by
    have hp : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have ht : ∀ j : Fin m,
        (if j = p.1.1 ∨ j = p.1.2 then w (right j) else 0) =
        (if j = p.1.1 then w (right j) else 0) +
        (if j = p.1.2 then w (right j) else 0) := by
      intro j
      by_cases h1 : j = p.1.1 <;> by_cases h2 : j = p.1.2 <;> simp_all
    simp_rw [ht]
    simp [Finset.sum_add_distrib]
  rw [literal_gamma_reduced]
  rcases r with k | (i | (i | (i | p)))
  · fin_cases k <;>
      simp [actualMatrix, literalCoeff, rowSide, edgeEnds, gammaAtC, degC, core, right] <;> ring
  · simp [actualMatrix, literalCoeff, rowSide, edgeEnds, gammaAtC, core, right]
  · simp [actualMatrix, literalCoeff, rowSide, edgeEnds, gammaAtC, core, right] <;> ring
  · have hfilter : (∑ j : Fin m, actualMatrix m
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) (right j) * w (right j)) =
        (∑ j : Fin m, w (right j)) - w (right i) := by
      convert hneSum i using 1
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j = i
      · simp [actualMatrix, literalCoeff, rowSide, edgeEnds, right, h]
      · simp [actualMatrix, literalCoeff, rowSide, edgeEnds, right, h, Ne.symm h]
    rw [hfilter]
    simp [actualMatrix, literalCoeff, rowSide, edgeEnds, gammaAtC, degC, core, right] <;> ring
  · have hfilter : (∑ j : Fin m, actualMatrix m
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) (right j) * w (right j)) =
        w (right p.1.1) + w (right p.1.2) := by
      convert htwoSum p using 1
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h1 : j = p.1.1 <;> by_cases h2 : j = p.1.2 <;>
        simp [actualMatrix, literalCoeff, rowSide, edgeEnds, right, h1, h2]
    rw [hfilter]
    simp [actualMatrix, literalCoeff, rowSide, edgeEnds, gammaAtC, core, right]

 theorem actualGamma_factor {m : ℕ} (R : Matrix (Coord m) (Coord m) ℝ) (r : Coord m) :
    actualGammaAtC R r = literalGammaAtC (R *ᵥ (fun _ => (1 : ℝ))) r := by
  unfold actualGammaAtC literalGammaAtC
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  by_cases hi : incident e (Sum.inl 2)
  · simp only [if_pos hi, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
  · simp [hi]

/-- The negative coefficient is forced for the exact right-inverse formula of the source. -/
theorem actual_negative_coefficient {m : ℕ} (hm : 2 ≤ m)
    (R : Matrix (Coord m) (Coord m) ℝ) (hR : actualMatrix m * R = 1) :
    actualGammaAtC R (core 1) = -((m : ℝ) + 2) * (m - 1) / 8 ∧
      actualGammaAtC R (core 1) < 0 := by
  rw [actualGamma_factor, actual_right_inverse_rows R hR, literal_gamma_at_c]
  have heq : gammaAtC (witness m) (core 1) = gammaBC (witness m) := by
    simp [gammaAtC, gammaBC, core]
  rw [heq]
  exact ⟨witness_coefficient m, witness_negative hm⟩

/-- The strict positive-weight consequence for the actual source formula. -/
theorem actual_positive_weights_unbounded (k : ℕ)
    (R : Matrix (Coord (8*k+2)) (Coord (8*k+2)) ℝ)
    (hR : actualMatrix (8*k+2) * R = 1) :
    ∃ a : Weight (8*k+2), (∀ j, 0 < a j) ∧ (∑ j, a j) = 1 ∧
      (∑ j, a j * actualGammaAtC R j) < -(k : ℝ) := by
  simpa only [actualGamma_factor, actual_right_inverse_rows R hR, literal_gamma_at_c]
    using positive_weights_unbounded k

/-- Literal singleton cuts coincide with degrees in any non-loop endpoint representation. -/
theorem finite_singleton_degree {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (hne : ∀ e, u e ≠ v e) (x : V) :
    finiteCutValue u v w {x} = edgeDegree u v w x := by
  unfold finiteCutValue edgeDegree
  apply Finset.sum_congr rfl
  intro e he
  have h := hne e
  by_cases hu : u e = x <;> by_cases hv : v e = x <;> simp_all

/-- Literal pair cuts give the degree identity when unordered endpoint pairs are unique. -/
theorem finite_pair_cut {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (w : E → ℝ) (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f) (e0 : E) :
    finiteCutValue u v w {u e0, v e0} = pairCutValue u v w e0 := by
  have hiff : ∀ e, ((u e = u e0 ∧ v e = v e0) ∨
      (u e = v e0 ∧ v e = u e0)) ↔ e = e0 := by
    intro e
    exact ⟨hunique e e0, fun h => by subst e; exact Or.inl ⟨rfl,rfl⟩⟩
  have hcol : ∀ e,
      (if (u e ∈ ({u e0,v e0} : Finset V) ∧ v e ∉ ({u e0,v e0} : Finset V)) ∨
          (v e ∈ ({u e0,v e0} : Finset V) ∧ u e ∉ ({u e0,v e0} : Finset V))
        then w e else 0) =
      (if u e = u e0 ∨ v e = u e0 then w e else 0) +
      (if u e = v e0 ∨ v e = v e0 then w e else 0) -
      2 * (if e = e0 then w e else 0) := by
    intro e
    simp only [← hiff e]
    have h0 := hne e0
    have h := hne e
    by_cases h1 : u e = u e0 <;> by_cases h2 : u e = v e0 <;>
      by_cases h3 : v e = u e0 <;> by_cases h4 : v e = v e0 <;> simp_all <;> ring
    all_goals exact (hne e0 (by symm; assumption)).elim
  unfold finiteCutValue
  simp_rw [hcol]
  simp [pairCutValue, edgeDegree, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- The singleton-x, taxon-y coefficient is exactly t_xy/2 for a simple pair model. -/
theorem finite_gamma_singleton_pair {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (w : E → ℝ) (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f) (e0 : E) :
    finiteGamma u v w {u e0} (v e0) = w e0 / 2 := by
  have hiff : ∀ e, ((u e = u e0 ∧ v e = v e0) ∨
      (u e = v e0 ∧ v e = u e0)) ↔ e = e0 := by
    intro e
    exact ⟨hunique e e0, fun h => by subst e; exact Or.inl ⟨rfl,rfl⟩⟩
  have hcol : ∀ e,
      (if (u e = v e0 ∨ v e = v e0) ∧
        ((u e ∈ ({u e0} : Finset V) ∧ v e ∉ ({u e0} : Finset V)) ∨
        (v e ∈ ({u e0} : Finset V) ∧ u e ∉ ({u e0} : Finset V))) then w e else 0) =
      if e = e0 then w e else 0 := by
    intro e
    simp only [← hiff e]
    have h0 := hne e0
    have h := hne e
    by_cases h1 : u e = u e0 <;> by_cases h2 : u e = v e0 <;>
      by_cases h3 : v e = u e0 <;> by_cases h4 : v e = v e0 <;> simp_all <;> ring
    all_goals exact (hne e0 (by symm; assumption)).elim
  unfold finiteGamma
  simp_rw [hcol]
  simp

/-- The broad density obstruction on literal cuts and literal coefficients, not surrogate rows. -/
theorem literal_pair_density_obstruction {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ) (selected : Finset E)
    (hne : ∀ e, u e ≠ v e)
    (hunique : ∀ e f, ((u e = u f ∧ v e = v f) ∨
      (u e = v f ∧ v e = u f)) → e = f)
    (hs : ∀ x, finiteCutValue u v w {x} = 1)
    (hp : ∀ e ∈ selected, finiteCutValue u v w {u e,v e} = 1)
    (hq : Fintype.card V < selected.card) :
    ∃ e, finiteGamma u v w {u e} (v e) < 0 := by
  have hd : ∀ x, edgeDegree u v w x = 1 := by
    intro x
    rw [← finite_singleton_degree u v w hne x]
    exact hs x
  have hpair : ∀ e ∈ selected, pairCutValue u v w e = 1 := by
    intro e he
    rw [← finite_pair_cut u v w hne hunique e]
    exact hp e he
  rcases pair_density_obstruction u v w selected hne hd hpair hq with ⟨e,he⟩
  refine ⟨e, ?_⟩
  rw [finite_gamma_singleton_pair u v w hne hunique e]
  linarith

end NegativePauplin
