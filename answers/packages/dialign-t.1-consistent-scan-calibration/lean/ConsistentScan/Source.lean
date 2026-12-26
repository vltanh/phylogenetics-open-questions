import ConsistentScan.Geometry
import ConsistentScan.Marginal
import ConsistentScan.Calibration
import ConsistentScan.Columns

namespace ConsistentScan

open scoped Classical

open scoped BigOperators

noncomputable section

/-- Ordered, labeled contiguous blocks. Distinct blocks may be adjacent: every
internal gap is allowed to be zero. The full fragment incidence is additional data. -/
structure Layout (R : Type*) where
  blocks : R → ℕ
  length : (r : R) → Fin (blocks r) → ℕ
  slack : R → ℕ
  positive : ∀ r j, 0 < length r j

abbrev Site {R : Type*} (L : Layout R) := Σ r : R, Σ j : Fin (L.blocks r), Fin (L.length r j)
abbrev InputSite {R : Type*} (L : Layout R) := Σ r : R, Fin (occupied (L.length r) + L.slack r)
abbrev Placement {R : Type*} (L : Layout R) := (r : R) → RowPlacement (L.blocks r) (L.slack r)

def place {R : Type*} (L : Layout R) (g : Placement L) : Site L ↪ InputSite L where
  toFun s := ⟨s.1, rowEmbedding (L.length s.1) (g s.1) s.2⟩
  inj' := by
    rintro ⟨r, s⟩ ⟨r', t⟩ h
    have hr : r = r' := congrArg Sigma.fst h
    subst r'
    have ht : rowEmbedding (L.length r) (g r) s =
        rowEmbedding (L.length r) (g r) t := by simpa using h
    have hs := (rowEmbedding (L.length r) (g r)).injective ht
    subst t
    rfl

@[simp] theorem place_row {R : Type*} (L : Layout R) (g : Placement L) (v : Site L) :
    (place L g v).1 = v.1 := rfl

theorem placement_card {R : Type*} [Fintype R] (L : Layout R) :
    Fintype.card (Placement L) =
      ∏ r, (L.slack r + L.blocks r).choose (L.blocks r) := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl (fun r _ => rowPlacement_card _ _)

/-- No overcount of labeled placements: different gap allocations really place
at least one covered residue at a different physical position. -/
theorem place_injective {R : Type*} (L : Layout R) :
    Function.Injective (place L) := by
  intro g h he
  funext r
  apply rowEmbedding_injective (L.length r) (L.positive r)
  apply Function.Embedding.ext
  intro s
  have hp := congrArg (fun f : Site L ↪ InputSite L => f ⟨r, s⟩) he
  change (⟨r, rowEmbedding (L.length r) (g r) s⟩ : InputSite L) =
    ⟨r, rowEmbedding (L.length r) (h r) s⟩ at hp
  exact eq_of_heq (Sigma.mk.inj hp).2

/-- A source fragment is two actual equal-length ungapped row intervals. -/
structure Fragment {R : Type*} (L : Layout R) where
  leftRow : R
  rightRow : R
  different : leftRow ≠ rightRow
  leftBlock : Fin (L.blocks leftRow)
  rightBlock : Fin (L.blocks rightRow)
  leftStart : ℕ
  rightStart : ℕ
  size : ℕ
  positive : 0 < size
  leftBound : leftStart + size ≤ L.length leftRow leftBlock
  rightBound : rightStart + size ≤ L.length rightRow rightBlock

def Fragment.leftSite {R : Type*} {L : Layout R} (f : Fragment L) (t : Fin f.size) : Site L :=
  ⟨f.leftRow, f.leftBlock, ⟨f.leftStart + t.val, by have := t.is_lt; have := f.leftBound; omega⟩⟩

def Fragment.rightSite {R : Type*} {L : Layout R} (f : Fragment L) (t : Fin f.size) : Site L :=
  ⟨f.rightRow, f.rightBlock, ⟨f.rightStart + t.val, by have := t.is_lt; have := f.rightBound; omega⟩⟩

theorem fragment_placement {R : Type*} {L : Layout R}
    (f : Fragment L) (g : Placement L) (t : Fin f.size) :
    ((place L g (f.leftSite t)).2).val =
        blockStart (L.length f.leftRow) (g f.leftRow) f.leftBlock + f.leftStart + t.val ∧
    ((place L g (f.rightSite t)).2).val =
        blockStart (L.length f.rightRow) (g f.rightRow) f.rightBlock + f.rightStart + t.val := by
  constructor <;> exact (Nat.add_assoc _ _ _).symm

/-- Physical order of covered row sites is exactly their template order. -/
theorem placed_order_iff {R : Type*} {L : Layout R} (g : Placement L)
    (r : R) (s t : Σ j : Fin (L.blocks r), Fin (L.length r j)) :
    rowEmbedding (L.length r) (g r) s < rowEmbedding (L.length r) (g r) t ↔
      s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2.val < t.2.val) := by
  rcases s with ⟨j, a⟩
  rcases t with ⟨k, b⟩
  rcases lt_trichotomy j k with hj | hj | hj
  · have hp := rowEmbedding_block_order (L.length r) (g r) ⟨j, a⟩ ⟨k, b⟩ hj
    simp [hj, hp]
  · subst k
    change blockStart (L.length r) (g r) j + a.val <
      blockStart (L.length r) (g r) j + b.val ↔ _
    simp
  · have hp := rowEmbedding_block_order (L.length r) (g r) ⟨k, b⟩ ⟨j, a⟩ hj
    have hnot : ¬ j < k := not_lt_of_ge hj.le
    have hne : j ≠ k := ne_of_gt hj
    simp [hnot, hne, not_lt_of_ge hp.le]

/-- Primitive comparisons are a set: overlapping fragments never create a
second independent draw of an already present residue pair. Row orientation is
fixed by the supplied fragment system (canonical row order for asymmetric matrices). -/
def fragmentEdges {R : Type*} {L : Layout R} (fs : List (Fragment L)) :
    Finset (Site L × Site L) := by
  classical
  exact fs.toFinset.biUnion (fun f =>
    Finset.univ.image (fun t : Fin f.size => (f.leftSite t, f.rightSite t)))

/-- A partial alignment witness is strictly increasing along every row and
puts every compared pair in the same column. Free uncovered letters can be
inserted between these columns. This is the source's simultaneous consistency. -/
structure Consistency {R : Type*} {L : Layout R} (fs : List (Fragment L)) where
  columns : ℕ
  col : Site L → Fin columns
  rowOrder : ∀ r (s t : Σ j : Fin (L.blocks r), Fin (L.length r j)),
    (s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2.val < t.2.val)) → col ⟨r, s⟩ < col ⟨r, t⟩
  aligned : ∀ f ∈ fs, ∀ t : Fin f.size, col (f.leftSite t) = col (f.rightSite t)

theorem consistency_edges {R : Type*} {L : Layout R}
    (fs : List (Fragment L)) (H : Consistency fs)
    (e : {e // e ∈ fragmentEdges fs}) : H.col e.val.1 = H.col e.val.2 := by
  classical
  obtain ⟨f, hf, he⟩ := Finset.mem_biUnion.mp e.property
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp he
  have ha := H.aligned f (List.mem_toFinset.mp hf) t
  simpa only [← ht] using ha

/-- Every compatible gap allocation preserves the actual partial-alignment
witness, including order constraints between fragments in different blocks. -/
theorem consistency_placed {R : Type*} {L : Layout R}
    (fs : List (Fragment L)) (H : Consistency fs) (g : Placement L)
    (r : R) (s t : Σ j : Fin (L.blocks r), Fin (L.length r j))
    (hst : rowEmbedding (L.length r) (g r) s < rowEmbedding (L.length r) (g r) t) :
    H.col ⟨r, s⟩ < H.col ⟨r, t⟩ :=
  H.rowOrder r s t ((placed_order_iff g r s t).mp hst)

def sourceScore {R A : Type*} {L : Layout R} (fs : List (Fragment L))
    (σ : A → A → ℤ) (x : Site L → A) : ℤ :=
  ∑ e ∈ fragmentEdges fs, σ (x e.1) (x e.2)

def inputMass {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (x : InputSite L → A) : ℚ :=
  ∏ u, p u.1 (x u)

def shapeMass {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (x : Site L → A) : ℚ :=
  ∏ v, p v.1 (x v)

/-- Essential source bridge: the actual whole-sequence null tail at every
literal placement equals the computable fixed-shape tail. It is proved from
coordinate injection and normalized row backgrounds, not supplied as a contract. -/
theorem source_tail_marginal {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (score : (Site L → A) → ℤ) (g : Placement L) (t : ℤ) :
    tail (inputMass L p) (fun x => score (fun v => x (place L g v))) t =
      tail (shapeMass L p) score t := by
  have hm := marginal_injective (place L g) (fun u a => p u.1 a)
    (fun u => hp u.1) (fun y => if t ≤ score y then (1 : ℚ) else 0)
  simp only [tail, eventMass, inputMass, shapeMass, mul_ite, mul_one, mul_zero, place_row] at hm ⊢
  convert hm using 1 <;> congr 2 <;> try exact Subsingleton.elim _ _
  all_goals
    funext x
    split_ifs <;> rfl

/-- The expected number of compatible significant placements is exactly Nq.
Placements may overlap arbitrarily and are not assumed independent. -/
theorem source_first_moment {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (score : (Site L → A) → ℤ) (t : ℤ) :
    (∑ x : InputSite L → A, inputMass L p x *
      ∑ g : Placement L, if t ≤ score (fun v => x (place L g v)) then (1 : ℚ) else 0) =
      (∏ r, ((L.slack r + L.blocks r).choose (L.blocks r) : ℚ)) *
        tail (shapeMass L p) score t := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (g : Placement L) :
      (∑ x : InputSite L → A, inputMass L p x *
        (if t ≤ score (fun v => x (place L g v)) then (1 : ℚ) else 0)) =
      tail (shapeMass L p) score t := by
    rw [← source_tail_marginal L p hp score g t]
    unfold tail eventMass
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : t ≤ score (fun v => x (place L g v)) <;> simp [hx]
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, placement_card]
  simp only [Nat.cast_prod]

/-- Certified scan bound for the source model. The cardinality is the exact
consistent-placement count, rather than a product of independent fragment counts. -/
theorem source_scan_bound {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (hn : ∀ r a, 0 ≤ p r a) (score : (Site L → A) → ℤ) (t : ℤ) :
    eventMass (inputMass L p)
      (fun x => ∃ g : Placement L, t ≤ score (fun v => x (place L g v))) ≤
      (∏ r, ((L.slack r + L.blocks r).choose (L.blocks r) : ℚ)) *
        tail (shapeMass L p) score t := by
  classical
  calc
    _ ≤ ∑ g : Placement L,
        tail (inputMass L p) (fun x => score (fun v => x (place L g v))) t := by
      apply eventMass_union_le
      intro x
      exact Finset.prod_nonneg (fun u _ => hn u.1 (x u))
    _ = _ := by
      simp_rw [source_tail_marginal L p hp]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, placement_card]
      simp only [Nat.cast_prod]

/-- Shifted primitive scores retain the literal fragment incidence. -/
def sourceNatScore {R A : Type*} {L : Layout R} (fs : List (Fragment L))
    (σ : A → A → ℕ) (x : Site L → A) : ℕ :=
  ∑ e ∈ fragmentEdges fs, σ (x e.1) (x e.2)

theorem source_score_is_graph {R A : Type*} {L : Layout R}
    (fs : List (Fragment L)) (σ : A → A → ℕ) (x : Site L → A) :
    sourceNatScore fs σ x =
      graphScore (fun e : {e // e ∈ fragmentEdges fs} => e.val.1)
        (fun e => e.val.2) σ x := by
  classical
  exact (Finset.sum_coe_sort (fragmentEdges fs) (fun e => σ (x e.1) (x e.2))).symm

/-- The exact column algorithm applies to actual consistent ungapped fragments. -/
theorem sourcePGF_columns {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (fs : List (Fragment L)) (H : Consistency fs)
    (p : R → A → ℚ) (σ : A → A → ℕ) :
    scorePGF (shapeMass L p) (sourceNatScore fs σ) =
      ∏ c, scorePGF
        (fun x : ColumnSite H.col c → A => ∏ v, p v.val.1 (x v))
        (localColumnScore H.col
          (fun e : {e // e ∈ fragmentEdges fs} => e.val.1)
          (fun e => e.val.2) (consistency_edges fs H) σ c) := by
  have hs : sourceNatScore fs σ =
      graphScore (fun e : {e // e ∈ fragmentEdges fs} => e.val.1)
        (fun e => e.val.2) σ := funext (source_score_is_graph fs σ)
  rw [hs]
  have h := graphPGF_columns H.col _ _ (consistency_edges fs H) (fun v a => p v.1 a) σ
  unfold shapeMass
  convert h using 1 <;> congr 2 <;> try exact Subsingleton.elim _ _
  funext c
  congr 1 <;> try exact Subsingleton.elim _ _
  funext x
  congr 2
  exact Subsingleton.elim _ _

/-- A per-comparison shift covers arbitrary finite integer substitution matrices;
it changes a fixed shape's statistic by one constant and therefore preserves all tails. -/
theorem source_score_shift {R A : Type*} {L : Layout R}
    (fs : List (Fragment L)) (σ : A → A → ℤ) (m : ℤ)
    (hm : ∀ a b, m ≤ σ a b) (x : Site L → A) :
    (sourceNatScore fs (fun a b => (σ a b - m).toNat) x : ℤ) =
      sourceScore fs σ x - (fragmentEdges fs).card * m := by
  classical
  simp only [sourceNatScore, sourceScore, Nat.cast_sum]
  have hterm (e : Site L × Site L) :
      (((σ (x e.1) (x e.2) - m).toNat : ℕ) : ℤ) = σ (x e.1) (x e.2) - m :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm _ _))
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]


theorem source_shifted_tail {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (fs : List (Fragment L))
    (σ : A → A → ℤ) (m : ℤ) (hm : ∀ a b, m ≤ σ a b) (t : ℤ) :
    tail (shapeMass L p) (sourceScore fs σ) t =
      eventMass (shapeMass L p) (fun x =>
        t - (fragmentEdges fs).card * m ≤
          (sourceNatScore fs (fun a b => (σ a b - m).toNat) x : ℤ)) := by
  unfold tail
  congr 1
  funext x
  apply propext
  have h := source_score_shift fs σ m hm x
  omega

set_option maxHeartbeats 2000000 in
/-- The clipped fixed-threshold scan bound, with the probability-one cap proved
from the normalized full sequence law. -/
theorem source_scan_bound_clipped {R A : Type*} [Fintype R] [Fintype A]
    (L : Layout R) (p : R → A → ℚ) (hp : ∀ r, ∑ a, p r a = 1)
    (hn : ∀ r a, 0 ≤ p r a) (score : (Site L → A) → ℤ) (t : ℤ) :
    eventMass (inputMass L p)
      (fun x => ∃ g : Placement L, t ≤ score (fun v => x (place L g v))) ≤
      min 1 ((∏ r, ((L.slack r + L.blocks r).choose (L.blocks r) : ℚ)) *
        tail (shapeMass L p) score t) := by
  classical
  apply le_min
  · calc
      _ ≤ eventMass (inputMass L p) (fun _ => True) := by
        apply eventMass_mono
        · intro x
          exact Finset.prod_nonneg (fun u _ => hn u.1 (x u))
        · exact fun _ _ => True.intro
      _ = 1 := by
        unfold eventMass
        simp only [ite_true, inputMass]
        have h := product_mass_one (fun (u : InputSite L) a => p u.1 a) (fun u => hp u.1)
        convert h using 1
        congr 2
        exact Subsingleton.elim _ _
  · exact source_scan_bound L p hp hn score t


end

end ConsistentScan
