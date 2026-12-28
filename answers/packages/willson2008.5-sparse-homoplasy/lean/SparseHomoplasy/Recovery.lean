module

public import SparseHomoplasy.Robust
public import SparseHomoplasy.Fan

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


variable {M : Network m k} {J : History k s} {f : Fin n ≃ Fin k}

lemma parent_size (iso : ArcIso N M f) (x : Fin n) :
    (parents N x).card = (parents M (f x)).card := by
  have eq : (parents N x).image f = parents M (f x) := by
    ext y
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact mem_parents.mpr ((iso.2.2 _ _).mp (mem_parents.mp hp))
    intro h
    obtain ⟨p, rfl⟩ := f.surjective y
    exact mem_image.mpr ⟨p, mem_parents.mpr ((iso.2.2 _ _).mpr (mem_parents.mp h)), rfl⟩
  rw [← eq, card_image_of_injective _ f.injective]

def pull (f : Fin n ≃ Fin k) (J : History k s) : History n s :=
  ⟨fun i x => J.bit i (f x), fun i => (J.origin i).map f.symm⟩

lemma pull_origin : (pull f J).origin i = some x ↔ J.origin i = some (f x) := by
  simp [pull, Option.map_eq_some_iff, Equiv.symm_apply_eq]

lemma pull_sparse (iso : ArcIso N M f) {g l : ℕ} (sp : SparseAt M J i g l) :
    SparseAt N (pull f J) i g l := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change J.bit i (f N.root) = false
    rw [iso.1, sp.1]
  · intro v o
    have h := sp.2.1 _ (pull_origin.mp o)
    exact ⟨h.1, fun hv p hp => h.2 ((parent_size iso v).symm.trans hv) _
      (mem_parents.mpr ((iso.2.2 _ _).mp (mem_parents.mp hp)))⟩
  · refine le_trans (card_le_card_of_injOn (Equiv.prodCongr f f) ?_
      (Equiv.prodCongr f f).injective.injOn) sp.2.2.1
    rintro ⟨u, v⟩ h
    obtain ⟨h, ne⟩ := mem_filter.mp h
    obtain ⟨a, n, bu, bv⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(iso.2.2 u v).mp a,
      (parent_size iso _).symm.trans n, bu, bv⟩, fun eq => ne (pull_origin.mpr eq)⟩
  · refine le_trans (card_le_card_of_injOn (Equiv.prodCongr f f) ?_
      (Equiv.prodCongr f f).injective.injOn) sp.2.2.2.1
    rintro ⟨u, v⟩ h
    obtain ⟨a, n, bu, bv⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(iso.2.2 u v).mp a, (parent_size iso _).symm.trans n, bu, bv⟩
  intro v hv
  have h := sp.2.2.2.2 (f v) (by rwa [← parent_size iso])
  constructor
  · intro bv
    rcases h.1 bv with o|⟨p, hp, b⟩
    · exact .inl (pull_origin.mpr o)
    obtain ⟨q, rfl⟩ := f.surjective p
    exact .inr ⟨q, mem_parents.mpr ((iso.2.2 _ _).mpr (mem_parents.mp hp)), b⟩
  exact fun p hp o =>
    h.2 _ (mem_parents.mpr ((iso.2.2 _ _).mp (mem_parents.mp hp))) (pull_origin.mp o)

lemma branch_full {g l : ℕ} (pos : 1 ≤ g + l)
    (degree : ∀ v ∉ N.samples, g + l + 2 ≤ (normalChildren N v).card) : Branching N :=
  fun v nv => ⟨by have := degree v nv; omega, fun _ _ _ _ _ => by have := degree v nv; omega⟩

namespace Proof

/-- Theorem `thm:fixed`. The state decoder commutes with labelled network isomorphism. -/
theorem same_realized {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (g l : ℕ) (f : Fin n ≃ Fin k)
    (iso : ArcIso N M f) (ac : Acyclic N) (hw : HasNormalWitnesses N)
    (degree : ∀ v ∉ N.samples, g + l + 2 ≤ (normalChildren N v).card)
    (same : ∀ i, Observation N H i = Observation M J i)
    (sp : ∀ i, SparseAt N H i g l) (sp' : ∀ i, SparseAt M J i g l) :
    ∀ i v, H.bit i v = J.bit i (f v) := by
  intro i v
  have names (x : Fin n) (h : x ∈ N.samples) : H.bit i x = (pull f J).bit i x := by
    obtain ⟨a, rfl⟩ := mem_samples.mp h
    change H.bit i (N.name a) = J.bit i (f (N.name a))
    rw [iso.2.1 a]
    exact congrFun (same i) a
  by_cases h : v ∈ N.samples
  · exact names _ h
  obtain ⟨p, fan⟩ := normal_child_fan N v ac hw
  have eq : endpointOnes N H i v p = endpointOnes N (pull f J) i v p := by
    unfold endpointOnes
    congr 1
    exact filter_congr fun c _ => by rw [names _ (fan.1 c).2]
  apply Bool.eq_iff_iff.mpr
  rw [full_fan_recovery N H i v g l p fan (degree v h) (sp i), eq]
  exact (full_fan_recovery N (pull f J) i v g l p fan (degree v h)
    (pull_sparse iso (sp' i))).symm

/-- Theorem `thm:recover`. Exact recovery of topology and states with sparse homoplasy. -/
theorem native_recovery {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (t : Fin n → ℕ) (r : Fin k → ℕ)
    (S T : Finset (Fin s)) (e g l : ℕ) (pos : 1 ≤ g + l)
    (c : Clock N t) (d : Clock M r)
    (deg : ∀ v ∉ N.samples, g + l + 2 ≤ (normalChildren N v).card)
    (deg' : ∀ v ∉ M.samples, g + l + 2 ≤ (normalChildren M v).card)
    (same : ∀ i, Observation N H i = Observation M J i)
    (cleanH : ∀ i ∈ S, Clean N H i) (cleanJ : ∀ i ∈ T, Clean M J i)
    (excH : ∀ i ∉ S, SparseAt N H i g l) (excJ : ∀ i ∉ T, SparseAt M J i g l)
    (fewH : (univ \ S).card ≤ e) (fewJ : (univ \ T).card ≤ e)
    (wH : Witnesses N H S (e + 1)) (wJ : Witnesses M J T (e + 1)) :
    ∃ f : Fin n ≃ Fin k, ArcIso N M f ∧ ∀ i v, H.bit i v = J.bit i (f v) := by
  have bn := branch_full pos deg
  have bm := branch_full pos deg'
  have source := clean_topology N M t r c d bn bm
  obtain ⟨f, iso⟩ := common_clean_topology N M H J S T e source same cleanH cleanJ fewH fewJ wH wJ
  refine ⟨f, iso, same_realized N M H J g l f iso c.acyclic (base_witness c bn) deg same ?_ ?_⟩
  · intro i
    by_cases h : i ∈ S
    · exact clean_sparse N H i g l c.acyclic c.source (cleanH _ h)
    exact excH _ h
  intro i
  by_cases h : i ∈ T
  · exact clean_sparse M J i g l d.acyclic d.source (cleanJ _ h)
  exact excJ _ h

/-- Theorem `thm:filtered`. Frequent patterns suffice on the hereditary branching domain. -/
theorem native_frequent {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (t : Fin n → ℕ) (r : Fin k → ℕ)
    (S T R : Finset (Fin s)) (e : ℕ) (c : Clock N t) (d : Clock M r)
    (bn : Branching N) (bm : Branching M)
    (same : ∀ i, Observation N H i = Observation M J i)
    (cleanH : ∀ i ∈ S, Clean N H i) (cleanJ : ∀ i ∈ T, Clean M J i)
    (fewH : (univ \ S).card ≤ e) (fewJ : (univ \ T).card ≤ e)
    (cover : ∀ i, Large (Observation N H) e i ↔
      ∃ j ∈ R, Observation N H i = Observation N H j)
    (wH : Witnesses N H (LargeSites S (Observation N H) e) 1)
    (wJ : Witnesses M J (LargeSites T (Observation M J) e) 1) :
    ∃ f : Fin n ≃ Fin k, ArcIso N M f := by
  have patterns {n} (A : Network m n) (z : Fin n → ℕ) (cl : Clock A z)
      (b : Branching A) : CleanPatternDetermines A := by
    refine clean_pattern A cl.acyclic cl.source (fun _ _ _ => cl.short) (base_witness cl b) ?_
    intro x hx
    obtain ⟨p, hp, q, hq, pq⟩ := two_children b hx
    exact ⟨p, hp, q, (mem_children.mp hq).1, pq⟩
  obtain ⟨H', ch, wh⟩ := frequent_clean_panel N H S R e (patterns N t c bn)
    cleanH fewH cover wH
  rw [funext same] at cover
  obtain ⟨J', cj, wj⟩ := frequent_clean_panel M J T R e (patterns M r d bm)
    cleanJ fewJ cover wJ
  refine clean_topology N M t r c d bn bm s H' J' R ?_ wh wj
  intro i hi
  exact ⟨(ch i hi).1, (cj i hi).1, (ch i hi).2.symm.trans ((same i).trans (cj i hi).2)⟩

end Proof

end SparseHomoplasy
