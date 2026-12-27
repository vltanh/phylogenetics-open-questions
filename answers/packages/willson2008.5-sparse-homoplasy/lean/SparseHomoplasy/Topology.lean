module

public import SparseHomoplasy.Compare

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


namespace Stage

def base (c : Clock N t) (b : Branching N) {S : Finset (Fin s)}
    (cl : ∀ i ∈ S, Clean N H i) (w : Witnesses N H S (e + 1)) : Stage N H t e where
  U := univ
  A := N.samples
  S := S
  clock := c
  branch := b
  root := source_active N
  active := subset_univ _
  up := fun _ _ _ _ => mem_univ _
  hidden := fun _ _ h => ⟨h, fun _ _ => mem_univ _⟩
  clean := cl
  markers := fun v _ => w.1 v
  losses := fun p v _ => w.2 p v

lemma arc_iff {D : Stage N H t e} (hx : x ∈ D.U) (hy : y ∈ D.U) :
    D.edge (D.row x) (D.row y) ↔ (x, y) ∈ N.arcs := by
  constructor
  · rintro ⟨a, ha, b, hb, eq, eq', ar⟩
    rwa [D.distinct ha hx eq, D.distinct hb hy eq'] at ar
  exact fun ar => ⟨x, hx, y, hy, rfl, rfl, ar⟩

lemma to_iso {M : Network m k} {J : History k s} {r : Fin k → ℕ}
    (D : Stage N H t e) (E : Stage M J r e) (full : D.U = univ) (full' : E.U = univ)
    (rows : ∀ a, D.row (N.name a) = E.row (M.name a))
    (idn : Same D E) : ∃ f : Fin n ≃ Fin k, ArcIso N M f := by
  have du (x : Fin n) : x ∈ D.U := full.symm ▸ mem_univ x
  have eu (y : Fin k) : y ∈ E.U := full'.symm ▸ mem_univ y
  have images (x : Fin n) : ∃ y, E.row y = D.row x := by
    have h : D.row x ∈ D.nodes := mem_image_of_mem _ (du x)
    rw [idn.1] at h
    obtain ⟨y, _, eq⟩ := mem_image.mp h
    exact ⟨y, eq⟩
  choose f hf using images
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      apply D.distinct (du _) (du _)
      rw [← hf, ← hf y, eq]
    intro y
    have h : E.row y ∈ E.nodes := mem_image_of_mem _ (eu y)
    rw [← idn.1] at h
    obtain ⟨x, _, eq⟩ := mem_image.mp h
    exact ⟨x, E.distinct (eu _) (eu _) ((hf _).trans eq)⟩
  refine ⟨Equiv.ofBijective f bij, E.distinct (eu _) (eu _) ?_,
    fun a => E.distinct (eu _) (eu _) ((hf _).trans (rows a)), ?_⟩
  · change E.row (f N.root) = E.row M.root
    rw [hf, D.root_row, E.root_row]
  intro x y
  change (x, y) ∈ N.arcs ↔ (f x, f y) ∈ M.arcs
  rw [← arc_iff (du x) (du y), ← arc_iff (eu (f x)) (eu (f y)), hf, hf, idn.2]

end Stage

lemma witness_survives {S T : Finset (Fin s)} {P : Fin s → Prop}
    [DecidablePred P] (w : e + 1 ≤ (S.filter P).card) (h : (S \ T).card ≤ e) :
    1 ≤ ((S ∩ T).filter P).card := by
  apply card_pos.mpr
  by_contra no
  have sub : S.filter P ⊆ S \ T := by
    intro i hi
    obtain ⟨hs, hp⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hs, fun ht =>
      no ⟨i, mem_filter.mpr ⟨mem_inter.mpr ⟨hs, ht⟩, hp⟩⟩⟩
  have := card_le_card sub
  omega

lemma reindex {S T : Finset (Fin s)} (H : History n s) (f : Fin s → Fin s)
    (matchSite : ∀ i ∈ S, ∃ j ∈ T, H.bit i = H.bit (f j) ∧ H.origin i = H.origin (f j))
    (h : Witnesses N H S 1) :
    Witnesses N ⟨fun i => H.bit (f i), fun i => H.origin (f i)⟩ T 1 := by
  constructor
  · intro v nv
    obtain ⟨i, hi⟩ := card_pos.mp (h.1 v nv)
    obtain ⟨hi, o⟩ := mem_filter.mp hi
    obtain ⟨j, hj, _, ho⟩ := matchSite i hi
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, ho.symm.trans o⟩⟩
  intro p v hh hp
  obtain ⟨i, hi⟩ := card_pos.mp (h.2 _ _ hh hp)
  obtain ⟨hi, bp, bv⟩ := mem_filter.mp hi
  obtain ⟨j, hj, be, _⟩ := matchSite i hi
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, (congrFun be p).symm.trans bp,
    (congrFun be v).symm.trans bv⟩⟩

namespace Proof

/-- Theorem `thm:clean`. The active profiles determine the labelled graph. -/
theorem clean_topology {m n k : ℕ} (N : Network m n) (M : Network m k)
    (t : Fin n → ℕ) (r : Fin k → ℕ) (c : Clock N t) (d : Clock M r)
    (b : Branching N) (b' : Branching M) : CleanIdentifies N M := by
  intro s H J S g w w'
  let D := Stage.base (e := 0) c b (fun i hi => (g i hi).1) w
  let E := Stage.base (e := 0) d b' (fun i hi => (g i hi).2.1) w'
  have rows (a : Fin m) : D.row (N.name a) = E.row (M.name a) := by
    ext i
    simp only [Stage.mem_row]
    constructor
    · rintro ⟨si, bx⟩
      exact ⟨si, (congrFun (g i si).2.2 a).symm.trans bx⟩
    rintro ⟨si, bx⟩
    exact ⟨si, (congrFun (g i si).2.2 a).trans bx⟩
  have eq : D.observed = E.observed := by
    change N.samples.image D.row = M.samples.image E.row
    rw [Network.samples, Network.samples, image_image, image_image]
    exact image_congr fun a _ => rows a
  exact D.to_iso E rfl rfl rows (Stage.compare_by_size _ D E le_rfl eq)

/-- Lemma `lem:retain`. A second erasure deletes at most the error budget from each family. -/
theorem retained_witnesses {m n s : ℕ} (N : Network m n) (H : History n s)
    (S T : Finset (Fin s)) (e : ℕ) (w : Witnesses N H S (e + 1))
    (loss : (S \ T).card ≤ e) : Witnesses N H (S ∩ T) 1 := by
  exact ⟨fun v hv => witness_survives (w.1 _ hv) loss,
    fun p v hh hp => witness_survives (w.2 p v hh hp) loss⟩

/-- Theorem `thm:common`. Transfer clean identifiability across unknown exceptional columns. -/
theorem common_clean_topology {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (S T : Finset (Fin s)) (e : ℕ)
    (source : CleanIdentifies N M)
    (same : ∀ i, Observation N H i = Observation M J i)
    (cleanH : ∀ i ∈ S, Clean N H i) (cleanJ : ∀ i ∈ T, Clean M J i)
    (fewH : (Finset.univ \ S).card ≤ e) (fewJ : (Finset.univ \ T).card ≤ e)
    (wH : Witnesses N H S (e + 1)) (wJ : Witnesses M J T (e + 1)) :
    ∃ f : Fin n ≃ Fin k, ArcIso N M f := by
  apply source s H J (S ∩ T)
  · intro i hi
    exact ⟨cleanH i (mem_inter.mp hi).1, cleanJ i (mem_inter.mp hi).2, same i⟩
  · exact retained_witnesses N H S T e wH (le_trans
      (card_le_card (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))) fewJ)
  rw [inter_comm]
  exact retained_witnesses M J T S e wJ (le_trans
    (card_le_card (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))) fewH)

/-- Theorem `thm:frequent`. Realize the frequent patterns by a clean panel retaining all markers. -/
theorem frequent_clean_panel {m n s : ℕ} (N : Network m n) (H : History n s)
    (S R : Finset (Fin s)) (e : ℕ) (source : CleanPatternDetermines N)
    (clean : ∀ i ∈ S, Clean N H i) (few : (Finset.univ \ S).card ≤ e)
    (cover : ∀ i, Large (Observation N H) e i ↔
      ∃ j ∈ R, Observation N H i = Observation N H j)
    (w : Witnesses N H (LargeSites S (Observation N H) e) 1) :
    ∃ J : History n s, (∀ i ∈ R, Clean N J i ∧ Observation N H i = Observation N J i) ∧
      Witnesses N J R 1 := by
  classical
  have select (i : Fin s) : ∃ j, i ∈ R → j ∈ S ∧ Observation N H i = Observation N H j := by
    by_cases hi : i ∈ R
    · have pos := (cover i).mpr ⟨i, hi, rfl⟩
      let A := univ.filter fun j => Observation N H j = Observation N H i
      have big : e < A.card := pos
      by_contra! no
      have sub : A ⊆ univ \ S := by
        intro j hj
        exact mem_sdiff.mpr ⟨mem_univ _, fun hs =>
          (no j).2 hs (mem_filter.mp hj).2.symm⟩
      exact (not_lt.mpr ((card_le_card sub).trans few)) big
    exact ⟨i, fun h => (hi h).elim⟩
  choose f hf using select
  refine ⟨⟨fun i => H.bit (f i), fun i => H.origin (f i)⟩,
    fun i hi => ⟨clean _ (hf i hi).1, (hf i hi).2⟩, reindex H f ?_ w⟩
  intro i hi
  obtain ⟨si, large⟩ := mem_filter.mp hi
  obtain ⟨j, hj, eq⟩ := (cover i).mp large
  exact ⟨j, hj, source s H H i (f j) (clean _ si) (clean _ (hf j hj).1)
    (eq.trans (hf j hj).2)⟩

end Proof

end SparseHomoplasy
