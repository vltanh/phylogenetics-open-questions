module
public import GreedyLoose.Defs

public noncomputable section
namespace GreedyLoose
open Finset

private theorem mem_pool {C : Profile} {p : Feature} :
    p ∈ pool C ↔ ∃ A ∈ C, p ∈ A := by
  induction C with
  | nil => simp [pool]
  | cons A C ih =>
    change p ∈ A ∪ pool C ↔ _
    simp [ih]

private theorem mem_close {X : Finset ℕ} {A : System} {p : Feature} :
    p ∈ close X A ↔ p ∈ base X ∨ ∃ q ∈ A, p = q ∨ (q.2.Nonempty ∧ p = (q.2, ∅)) := by
  simp only [close, mem_union, mem_image, mem_filter]
  constructor
  · rintro ((hp | hp) | ⟨q, ⟨hq, hh⟩, rfl⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨p, hp, Or.inl rfl⟩
    · exact Or.inr ⟨q, hq, Or.inr ⟨hh, rfl⟩⟩
  · rintro (hp | ⟨q, hq, rfl | ⟨hh, rfl⟩⟩)
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hq)
    · exact Or.inr ⟨q, ⟨hq, hh⟩, rfl⟩

private theorem base_empty {X : Finset ℕ} {p : Feature} (hp : p ∈ base X) : p.2 = ∅ := by
  simp only [base, mem_insert, mem_image] at hp
  rcases hp with rfl | ⟨x, _, rfl⟩ <;> rfl

private theorem close_mono {X : Finset ℕ} {A B : System} (h : A ⊆ B) :
    close X A ⊆ close X B := by
  intro p hp
  rcases mem_close.mp hp with hp | ⟨q, hq, hr⟩
  · exact mem_close.mpr (Or.inl hp)
  · exact mem_close.mpr (Or.inr ⟨q, h hq, hr⟩)

private theorem base_subset_close (X : Finset ℕ) (A : System) :
    base X ⊆ close X A := fun _ hp => mem_close.mpr (Or.inl hp)

private theorem subset_close (X : Finset ℕ) (A : System) :
    A ⊆ close X A := fun p hp => mem_close.mpr (Or.inr ⟨p, hp, Or.inl rfl⟩)

private theorem close_idem (X : Finset ℕ) (A : System) :
    close X (close X A) = close X A := by
  apply le_antisymm _ (subset_close _ _)
  intro p hp
  rcases mem_close.mp hp with hp | ⟨q, hq, rfl | ⟨hh, rfl⟩⟩
  · exact base_subset_close _ _ hp
  · exact hq
  · rcases mem_close.mp hq with hq | ⟨r, hr, rfl | ⟨_, rfl⟩⟩
    · exact False.elim (by simp [base_empty hq] at hh)
    · exact mem_close.mpr (Or.inr ⟨_, hr, Or.inr ⟨hh, rfl⟩⟩)
    · exact False.elim (by simp at hh)

private theorem closed_subsystem {X : Finset ℕ} {A B : System}
    (hB : compatible X B) (hA : close X A = A) (h : A ⊆ B) : compatible X A := by
  exact ⟨hA, fun p hp => hB.2.1 p (h hp), fun p hp q hq => hB.2.2.1 p (h hp) q (h hq),
    fun p hp q hq r hr => hB.2.2.2 p (h hp) q (h hq) r (h hr)⟩

private theorem feasible_antitone {X : Finset ℕ} {A B : System} (h : A ⊆ B)
    (hB : feasible X B) : feasible X A :=
  closed_subsystem hB (close_idem _ _) (close_mono h)

private theorem base_in_row {X : Finset ℕ} {A : System} (h : compatible X A) :
    base X ⊆ A := h.1 ▸ base_subset_close X A

private theorem base_in_pool {X : Finset ℕ} {C : Profile} (h : valid X C) :
    base X ⊆ pool C := by
  obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil C h.2.1
  intro p hp
  exact mem_pool.mpr ⟨A, hA, base_in_row (h.2.2 A hA) hp⟩

private theorem close_in_pool {X : Finset ℕ} {C : Profile} (h : valid X C) {P : System}
    (hP : P ⊆ pool C) : close X P ⊆ pool C := by
  intro p hp
  rcases mem_close.mp hp with hp | ⟨q, hq, rfl | ⟨hh, rfl⟩⟩
  · exact base_in_pool h hp
  · exact hP hq
  · obtain ⟨A, hA, hqA⟩ := mem_pool.mp (hP hq)
    exact mem_pool.mpr ⟨A, hA, (h.2.2 A hA).1 ▸
      mem_close.mpr (Or.inr ⟨q, hqA, Or.inr ⟨hh, rfl⟩⟩)⟩

private theorem single_feasible {X : Finset ℕ} {C : Profile} (h : valid X C)
    {p : Feature} (hp : p ∈ pool C) : feasible X {p} := by
  obtain ⟨A, hA, hpA⟩ := mem_pool.mp hp
  have hrow := h.2.2 A hA
  apply closed_subsystem hrow (close_idem _ _)
  rw [← hrow.1]
  exact close_mono (singleton_subset_iff.mpr hpA)

private theorem empty_feasible {X : Finset ℕ} {C : Profile} (h : valid X C) :
    feasible X ∅ := by
  have hp : (X, (∅ : Finset ℕ)) ∈ pool C := base_in_pool h (by simp [base])
  exact feasible_antitone (empty_subset _) (single_feasible h hp)

private theorem mem_edges {X : Finset ℕ} {C : Profile} {E : System} :
    E ∈ edges X C ↔ E ⊆ vertices X C ∧ ¬ feasible X E ∧
      ∀ D ⊆ E, D ≠ E → feasible X D := by
  classical
  simp [edges]

theorem obstruction_test {X : Finset ℕ} {C : Profile} {A : System}
    (ha : A ⊆ vertices X C) : feasible X A ↔ independent (edges X C) A := by
  constructor
  · intro h E he hE
    exact (mem_edges.mp he).2.1 (feasible_antitone hE h)
  · intro h
    classical
    by_contra hinfeasible
    have minimal : ∀ P ⊆ A, ¬ feasible X P → ∃ E ∈ edges X C, E ⊆ P := by
      intro P
      induction P using Finset.strongInductionOn with
      | _ P ih =>
        intro hP hbad
        by_cases hsmall : ∀ D ⊆ P, D ≠ P → feasible X D
        · exact ⟨P, mem_edges.mpr ⟨hP.trans ha, hbad, hsmall⟩, Subset.rfl⟩
        · push Not at hsmall
          obtain ⟨D, hD, hne, hbadD⟩ := hsmall
          obtain ⟨E, he, hED⟩ := ih D (Finset.ssubset_iff_subset_ne.mpr ⟨hD, hne⟩) (hD.trans hP) hbadD
          exact ⟨E, he, hED.trans hD⟩
    obtain ⟨E, he, hE⟩ := minimal A Subset.rfl hinfeasible
    exact h E he hE

private theorem local_witness {X : Finset ℕ} {C : Profile} (h : valid X C)
    {A : System} (ha : A ⊆ pool C) (bad : ¬ feasible X A) :
    ∃ D ⊆ A, D.card ≤ 3 ∧ ¬ feasible X D := by
  classical
  have good : ∀ p ∈ close X A, p.1.Nonempty ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 ⊆ X := by
    intro p hp
    obtain ⟨T, hT, hmem⟩ := mem_pool.mp (close_in_pool h ha hp)
    exact (h.2.2 T hT).2.1 p hmem
  have witness : ∀ p ∈ close X A, ∃ q ∈ A ∪ {p}, p ∈ close X {q} ∧ ({q} ⊆ A ∨ p ∈ base X) := by
    intro p hp
    rcases mem_close.mp hp with hp | ⟨q, hq, hr⟩
    · exact ⟨p, mem_union_right _ (mem_singleton_self _), base_subset_close _ _ hp, Or.inr hp⟩
    · exact ⟨q, mem_union_left _ hq, mem_close.mpr (Or.inr ⟨q, mem_singleton_self _, hr⟩),
        Or.inl (singleton_subset_iff.mpr hq)⟩
  have gather (p q r : Feature) (hp : p ∈ close X A) (hq : q ∈ close X A)
      (hr : r ∈ close X A) : ∃ D ⊆ A, D.card ≤ 3 ∧ p ∈ close X D ∧ q ∈ close X D ∧ r ∈ close X D := by
    obtain ⟨a, _, hpa, hA⟩ := witness p hp
    obtain ⟨b, _, hqb, hB⟩ := witness q hq
    obtain ⟨c, _, hrc, hC⟩ := witness r hr
    let D := ({a,b,c} : System) ∩ A
    have carries (f v : Feature) (hv : v ∈ ({a,b,c} : System))
        (hf : f ∈ close X {v}) (hV : {v} ⊆ A ∨ f ∈ base X) : f ∈ close X D := by
      rcases hV with hV | hV
      · exact close_mono (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv, hV (mem_singleton_self _)⟩)) hf
      · exact base_subset_close _ _ hV
    exact ⟨D, inter_subset_right, (card_le_card inter_subset_left).trans card_le_three,
      carries p a (by simp) hpa hA, carries q b (by simp) hqb hB, carries r c (by simp) hrc hC⟩
  by_cases pairs : ∀ p ∈ close X A, ∀ q ∈ close X A, p ≠ q → pairOK p q
  · have triples : ¬ ∀ p ∈ close X A, ∀ q ∈ close X A, ∀ r ∈ close X A, ¬badTriple p q r :=
      fun ht => bad ⟨close_idem _ _, good, pairs, ht⟩
    push Not at triples
    obtain ⟨p, hp, q, hq, r, hr, htriple⟩ := triples
    obtain ⟨D, hd, hc, hp', hq', hr'⟩ := gather p q r hp hq hr
    exact ⟨D, hd, hc, fun hD => hD.2.2.2 p hp' q hq' r hr' htriple⟩
  · push Not at pairs
    obtain ⟨p, hp, q, hq, hpq, hpair⟩ := pairs
    obtain ⟨D, hd, hc, hp', hq', _⟩ := gather p q q hp hq hq
    exact ⟨D, hd, hc, fun hD => hpair (hD.2.2.1 p hp' q hq' hpq)⟩

theorem obstruction_card {X : Finset ℕ} {C : Profile} (h : valid X C) {E : System}
    (he : E ∈ edges X C) : E.card = 2 ∨ E.card = 3 := by
  obtain ⟨hV, hbad, hminimal⟩ := mem_edges.mp he
  have hpool : E ⊆ pool C := hV.trans sdiff_subset
  obtain ⟨D, hd, hc, hD⟩ := local_witness h hpool hbad
  have eq : D = E := by
    by_contra hne
    exact hD (hminimal D hd hne)
  have lower : 2 ≤ E.card := by
    by_contra! hsmall
    have hempty := empty_feasible h
    by_cases hzero : E.card = 0
    · exact hbad (card_eq_zero.mp hzero ▸ hempty)
    · have hone : E.card = 1 := by omega
      obtain ⟨p, rfl⟩ := card_eq_one.mp hone
      exact hbad (single_feasible h (hpool (mem_singleton_self _)))
  rw [eq] at hc
  omega


private theorem close_sdiff (X : Finset ℕ) (A : System) :
    close X (A \ base X) = close X A := by
  apply le_antisymm (close_mono sdiff_subset)
  intro p hp
  rcases mem_close.mp hp with hp | ⟨q, hq, hr⟩
  · exact base_subset_close _ _ hp
  · by_cases hqb : q ∈ base X
    · rcases hr with rfl | ⟨hn, _⟩
      · exact base_subset_close _ _ hqb
      · simp [base_empty hqb] at hn
    · exact mem_close.mpr (Or.inr ⟨q, mem_sdiff.mpr ⟨hq, hqb⟩, hr⟩)

private theorem diff_in_vertices {X : Finset ℕ} {C : Profile} {A : System}
    (ha : A ⊆ pool C) : A \ base X ⊆ vertices X C := by
  intro p hp
  exact mem_sdiff.mpr ⟨ha (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩

private theorem extends_maximal {X : Finset ℕ} {C : Profile} {A : System}
    (hp : A ⊆ pool C) (ha : compatible X A) :
    ∃ M, maximalSystem X C M ∧ A ⊆ M := by
  classical
  let candidates := (pool C).powerset.filter (fun T => compatible X T ∧ A ⊆ T)
  have nonempty : candidates.Nonempty := ⟨A, mem_filter.mpr ⟨mem_powerset.mpr hp, ha, Subset.rfl⟩⟩
  obtain ⟨M, hm, hmax⟩ := exists_max_image candidates Finset.card nonempty
  obtain ⟨hmPool, hmValid, hmContains⟩ := mem_filter.mp hm
  refine ⟨M, ⟨mem_powerset.mp hmPool, hmValid, ?_⟩, hmContains⟩
  intro T ht htValid htM
  have htCandidate : T ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr ht, htValid, hmContains.trans htM⟩
  exact eq_of_subset_of_card_le htM (hmax T htCandidate)

theorem universal_loose {X : Finset ℕ} {C : Profile} (h : valid X C) :
    compatible X (loose X C) ∧ ∀ p ∈ pool C,
      (p ∈ loose X C ↔ ∀ A, maximalSystem X C A → p ∈ A) := by
  classical
  have unpack (p : Feature) :
      p ∈ loose X C ↔ p ∈ base X ∨ (p ∈ vertices X C ∧ ∀ e ∈ edges X C, p ∉ e) := by
    simp [loose]
  have loPool : loose X C ⊆ pool C := by
    intro p hp
    rcases (unpack p).mp hp with hp | ⟨hp, _⟩
    · exact base_in_pool h hp
    · exact (mem_sdiff.mp hp).1
  have common : ∀ p ∈ pool C, p ∈ loose X C ↔ ∀ A, maximalSystem X C A → p ∈ A := by
    intro p hp
    constructor
    · intro hl A hA
      rcases (unpack p).mp hl with hb | ⟨hv, hi⟩
      · exact base_in_row hA.2.1 hb
      let P := insert p (A \ base X)
      have hV : P ⊆ vertices X C :=
        insert_subset_iff.mpr ⟨hv, diff_in_vertices hA.1⟩
      have hFeasible : feasible X (A \ base X) := by
        unfold feasible
        rw [close_sdiff, hA.2.1.1]
        exact hA.2.1
      have hPrev := (obstruction_test (diff_in_vertices hA.1)).mp hFeasible
      have hInd : independent (edges X C) P := by
        intro e he heP
        apply hPrev e he
        intro q hq
        rcases mem_insert.mp (heP hq) with rfl | hq'
        · exact False.elim (hi e he hq)
        · exact hq'
      have hT := (obstruction_test hV).mpr hInd
      have hSub : A ⊆ close X P := by
        rw [← hA.2.1.1, ← close_sdiff X A]
        exact close_mono (subset_insert _ _)
      have eq := hA.2.2 (close X P) (close_in_pool h (hV.trans sdiff_subset)) hT hSub
      rw [eq]
      exact subset_close _ _ (mem_insert_self _ _)
    · intro hc
      by_cases hb : p ∈ base X
      · exact (unpack p).mpr (Or.inl hb)
      have hV : p ∈ vertices X C := mem_sdiff.mpr ⟨hp, hb⟩
      apply (unpack p).mpr
      refine Or.inr ⟨hV, ?_⟩
      intro e he hpe
      have hed := mem_edges.mp he
      have hSeed := hed.2.2 (e.erase p) (erase_subset _ _) (by
        intro heq
        exact notMem_erase p e (heq.symm ▸ hpe))
      have hSeedPool := close_in_pool h ((erase_subset p e).trans (hed.1.trans sdiff_subset))
      obtain ⟨A, hA, hsub⟩ := extends_maximal hSeedPool hSeed
      apply hed.2.1
      have heA : e ⊆ A := by
        intro q hq
        by_cases hqp : q = p
        · exact hqp ▸ hc A hA
        · exact hsub (subset_close _ _ (mem_erase.mpr ⟨hqp, hq⟩))
      exact closed_subsystem hA.2.1 (close_idem _ _) (hA.2.1.1 ▸ close_mono heA)
  refine ⟨?_, common⟩
  have hClosed : close X (loose X C) = loose X C := by
    apply le_antisymm _ (subset_close _ _)
    intro p hp
    apply (common p (close_in_pool h loPool hp)).mpr
    intro A hA
    have hsub : loose X C ⊆ A := fun q hq => (common q (loPool hq)).mp hq A hA
    exact hA.2.1.1 ▸ close_mono hsub hp
  have hIndependent : independent (edges X C) (loose X C \ base X) := by
    intro e he hes
    have hpos : e.Nonempty := by
      rcases obstruction_card h he with h2 | h3 <;> exact card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hpos
    obtain ⟨hl, hb⟩ := mem_sdiff.mp (hes hp)
    rcases (unpack p).mp hl with hbase | ⟨_, isolated⟩
    · exact hb hbase
    · exact isolated e he hp
  have hFeasible := (obstruction_test (diff_in_vertices loPool)).mpr hIndependent
  unfold feasible at hFeasible
  rwa [close_sdiff, hClosed] at hFeasible


private theorem independent_diff (X : Finset ℕ) (C : Profile) (A : System) :
    independent (edges X C) A ↔ independent (edges X C) (A \ base X) := by
  constructor
  · intro h e he hes
    exact h e he (hes.trans sdiff_subset)
  · intro h e he hes
    apply h e he
    intro p hp
    exact mem_sdiff.mpr ⟨hes hp, (mem_sdiff.mp ((mem_edges.mp he).1 hp)).2⟩

private theorem test_close {X : Finset ℕ} {C : Profile} {A : System} (ha : A ⊆ pool C) :
    independent (edges X C) A ↔ compatible X (close X A) := by
  rw [independent_diff X C A, ← obstruction_test (diff_in_vertices ha), feasible, close_sdiff]

private theorem greedy_cons (X : Finset ℕ) (C : Profile) (seed : System)
    (p : Feature) (ps : List Feature) :
    greedy X C seed (p :: ps) =
      greedy X C (greedyStep X C seed p) ps := by
  classical
  rfl

private theorem greedy_extension {X : Finset ℕ} {C : Profile} (h : valid X C)
    (seed : System) (hs : compatible X seed) (hp : seed ⊆ pool C) (order : List Feature)
    (ho : ∀ p ∈ order, p ∈ pool C) :
    extension X C seed (greedy X C seed order) := by
  classical
  induction order generalizing seed with
  | nil => exact ⟨Subset.rfl, hp, hs⟩
  | cons p ps ih =>
    rw [greedy_cons]
    have ht : ∀ q ∈ ps, q ∈ pool C := fun q hq => ho q (List.mem_cons_of_mem _ hq)
    by_cases hi : independent (edges X C) (insert p seed)
    · simp only [greedyStep, ite_eq_left hi]
      have hNew := insert_subset_iff.mpr ⟨ho p List.mem_cons_self, hp⟩
      have ext := ih _ ((test_close hNew).mp hi) (close_in_pool h hNew) ht
      exact ⟨(subset_insert _ _).trans ((subset_close _ _).trans ext.1), ext.2⟩
    · simp only [greedyStep, ite_eq_right hi]
      exact ih seed hs hp ht

private theorem lex_cons {p : Feature} {ps : List Feature} {A T : System}
    (head : p ∈ A ↔ p ∈ T) (tail : lexAtLeast ps A T) : lexAtLeast (p :: ps) A T := by
  classical
  rcases tail with eq | ⟨q, hq, hA, hT, hprev⟩
  · exact Or.inl eq
  · have hpq : p ≠ q := by
      rintro rfl
      exact hT (head.mp hA)
    refine Or.inr ⟨q, List.mem_cons_of_mem _ hq, hA, hT, ?_⟩
    intro r hr hlt
    by_cases hpr : p = r
    · exact hpr ▸ head
    · rw [List.idxOf_cons_ne _ hpr, List.idxOf_cons_ne _ hpq] at hlt
      exact hprev r (by simpa [Ne.symm hpr] using hr) (Nat.lt_of_succ_lt_succ hlt)

theorem greedy_optimal {X : Finset ℕ} {C : Profile} (h : valid X C) (seed : System)
    (hs : compatible X seed) (hp : seed ⊆ pool C) (order : List Feature)
    (ho : order.Nodup ∧ order.toFinset = vertices X C) :
    extension X C seed (greedy X C seed order) ∧
    ∀ T, extension X C seed T → lexAtLeast order (greedy X C seed order) T := by
  classical
  have hOrder : ∀ p ∈ order, p ∈ vertices X C := by
    intro p hp
    rw [← ho.2]
    exact List.mem_toFinset.mpr hp
  refine ⟨greedy_extension h seed hs hp order (fun p hp => (mem_sdiff.mp (hOrder p hp)).1), ?_⟩
  have lexAux (L : List Feature) (A T : System) (hA : compatible X A) (hP : A ⊆ pool C)
      (hL : ∀ p ∈ L, p ∈ pool C) (cover : ∀ p ∈ vertices X C, p ∈ L ∨ (p ∈ A ↔ p ∈ T))
      (ext : extension X C A T) : lexAtLeast L (greedy X C A L) T := by
    induction L generalizing A with
    | nil =>
      apply Or.inl
      change A = T
      refine le_antisymm ext.1 ?_
      intro x hx
      by_cases hb : x ∈ base X
      · exact base_in_row hA hb
      · have hxV : x ∈ vertices X C := mem_sdiff.mpr ⟨ext.2.1 hx, hb⟩
        rcases cover x hxV with no | agree
        · simp at no
        · exact agree.mpr hx
    | cons p ps ih =>
      rw [greedy_cons]
      have hTail : ∀ q ∈ ps, q ∈ pool C := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hInsert : insert p A ⊆ pool C := insert_subset_iff.mpr ⟨hL p List.mem_cons_self, hP⟩
      by_cases hi : independent (edges X C) (insert p A)
      · simp only [greedyStep, ite_eq_left hi]
        let B := close X (insert p A)
        have hB := (test_close hInsert).mp hi
        have hBP := close_in_pool h hInsert
        have hBA : A ⊆ B := (subset_insert _ _).trans (subset_close _ _)
        have hBP' : p ∈ B := subset_close _ _ (mem_insert_self _ _)
        have hNext := greedy_extension h B hB hBP ps hTail
        have hpResult := hNext.1 hBP'
        by_cases hpT : p ∈ T
        · have hBT : B ⊆ T :=
            ext.2.2.1 ▸ close_mono (insert_subset_iff.mpr ⟨hpT, ext.1⟩)
          have hCover : ∀ q ∈ vertices X C, q ∈ ps ∨ (q ∈ B ↔ q ∈ T) := by
            intro q hq
            rcases cover q hq with hm | agree
            · rcases List.mem_cons.mp hm with rfl | ht
              · exact Or.inr (iff_of_true hBP' hpT)
              · exact Or.inl ht
            · exact Or.inr ⟨fun hq => hBT hq, fun hq => hBA (agree.mpr hq)⟩
          exact lex_cons (iff_of_true hpResult hpT) (ih B hB hBP hTail hCover ⟨hBT, ext.2⟩)
        · refine Or.inr ⟨p, List.mem_cons_self, hpResult, hpT, ?_⟩
          intro q hq hlt
          simp at hlt
      · simp only [greedyStep, ite_eq_right hi]
        have obstructed (U : System) (hU : extension X C A U) : p ∉ U := by
          intro hm
          have hSub := insert_subset_iff.mpr ⟨hm, hU.1⟩
          exact hi ((test_close hInsert).mpr
            (closed_subsystem hU.2.2 (close_idem _ _) (hU.2.2.1 ▸ close_mono hSub)))
        have hResult := greedy_extension h A hA hP ps hTail
        have hpA : p ∉ A := fun hm => obstructed A ⟨Subset.rfl, hP, hA⟩ hm
        have hCover : ∀ q ∈ vertices X C, q ∈ ps ∨ (q ∈ A ↔ q ∈ T) := by
          intro q hq
          rcases cover q hq with hm | agree
          · rcases List.mem_cons.mp hm with rfl | hm
            · exact Or.inr (iff_of_false hpA (obstructed T ext))
            · exact Or.inl hm
          · exact Or.inr agree
        exact lex_cons (iff_of_false (obstructed _ hResult) (obstructed T ext))
          (ih A hA hP hTail hCover ext)
  intro T ext
  exact lexAux order seed T hs hp (fun p hp => (mem_sdiff.mp (hOrder p hp)).1)
    (fun p hp => Or.inl (List.mem_toFinset.mp (ho.2.symm ▸ hp))) ext


private theorem support_step (A : System) (C : Profile) (p : Feature) :
    support (A :: C) p = support C p + if p ∈ A then 1 else 0 := by
  by_cases h : p ∈ A <;> simp [support, h]

private theorem support_mono {C : Profile} {p q : Feature}
    (h : ∀ A ∈ C, p ∈ A → q ∈ A) : support C p ≤ support C q := by
  induction C with
  | nil => simp [support]
  | cons A C ih =>
    have ih' := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    rw [support_step, support_step]
    by_cases hp : p ∈ A
    · have hq := h A List.mem_cons_self hp
      simp only [ite_eq_left hp, ite_eq_left hq, Nat.add_le_add_iff_right]
      exact ih'
    · simpa [hp] using ih'.trans (Nat.le_add_right (support C q) _)

private theorem support_two {C : Profile} {p q : Feature}
    (hp : C.length < 2 * support C p) (hq : C.length < 2 * support C q) :
    ∃ A ∈ C, p ∈ A ∧ q ∈ A := by
  by_contra hnone
  have bound : ∀ L : Profile, (∀ A ∈ L, ¬ (p ∈ A ∧ q ∈ A)) →
      support L p + support L q ≤ L.length := by
    intro L
    induction L with
    | nil => simp [support]
    | cons A L ih =>
      intro hmiss
      have htail := ih (fun B hB => hmiss B (List.mem_cons_of_mem _ hB))
      have hhead := hmiss A List.mem_cons_self
      rw [support_step, support_step, List.length_cons]
      by_cases hp : p ∈ A <;> by_cases hq : q ∈ A <;> simp_all <;> omega
  have hbound := bound C (fun A hA hab => hnone ⟨A, hA, hab⟩)
  omega

private theorem support_three {C : Profile} {p q r : Feature}
    (hp : 2 * C.length < 3 * support C p) (hq : 2 * C.length < 3 * support C q)
    (hr : 2 * C.length < 3 * support C r) : ∃ A ∈ C, p ∈ A ∧ q ∈ A ∧ r ∈ A := by
  by_contra hnone
  have bound : ∀ L : Profile, (∀ A ∈ L, ¬ (p ∈ A ∧ q ∈ A ∧ r ∈ A)) →
      support L p + support L q + support L r ≤ 2 * L.length := by
    intro L
    induction L with
    | nil => simp [support]
    | cons A L ih =>
      intro hmiss
      have htail := ih (fun B hB => hmiss B (List.mem_cons_of_mem _ hB))
      have hhead := hmiss A List.mem_cons_self
      rw [support_step, support_step, support_step, List.length_cons]
      by_cases hp : p ∈ A <;> by_cases hq : q ∈ A <;> by_cases hr : r ∈ A <;>
        simp_all <;> omega
  have hbound := bound C (fun A hA hab => hnone ⟨A, hA, hab⟩)
  omega

theorem default_protection {X : Finset ℕ} {C : Profile} (h : valid X C) :
    compatible X (defaultSeed C) ∧ defaultSeed C ⊆ pool C := by
  classical
  have positive : 0 < C.length := by
    cases C with
    | nil => exact False.elim (h.2.1 rfl)
    | cons A C => simp
  have mem_seed (p : Feature) :
      p ∈ defaultSeed C ↔ p ∈ pool C ∧
        (if p.2.Nonempty then 2 * C.length < 3 * support C p else C.length < 2 * support C p) := by
    simp [defaultSeed]
  have pooled : defaultSeed C ⊆ pool C := fun p hp => ((mem_seed p).mp hp).1
  have base_seed : base X ⊆ defaultSeed C := by
    intro p hp
    have counted : support C p = C.length := by
      unfold support
      rw [List.filter_eq_self.mpr (fun A hA => decide_eq_true (base_in_row (h.2.2 A hA) hp))]
    exact (mem_seed p).mpr ⟨base_in_pool h hp, by simp [base_empty hp, counted]; omega⟩
  have half (p : Feature) (hp : p ∈ defaultSeed C) : C.length < 2 * support C p := by
    have hf := ((mem_seed p).mp hp).2
    split at hf <;> omega
  have closed : close X (defaultSeed C) = defaultSeed C := by
    apply le_antisymm _ (subset_close _ _)
    intro p hp
    rcases mem_close.mp hp with hb | ⟨q, hq, rfl | ⟨hqn, rfl⟩⟩
    · exact base_seed hb
    · exact hq
    · have companion (A : System) (hA : A ∈ C) (hqm : q ∈ A) : (q.2, ∅) ∈ A :=
        (h.2.2 A hA).1 ▸ mem_close.mpr (Or.inr ⟨q, hqm, Or.inr ⟨hqn, rfl⟩⟩)
      obtain ⟨A, hA, hqA⟩ := mem_pool.mp (pooled hq)
      have hle := support_mono companion
      exact (mem_seed _).mpr ⟨mem_pool.mpr ⟨A, hA, companion A hA hqA⟩, by
        simp
        have hf := half q hq
        omega⟩
  refine ⟨⟨closed, ?_, ?_, ?_⟩, pooled⟩
  · intro p hp
    obtain ⟨A, hA, hmp⟩ := mem_pool.mp (pooled hp)
    exact (h.2.2 A hA).2.1 p hmp
  · intro p hp q hq hne
    obtain ⟨A, hA, hmp, hmq⟩ := support_two (half p hp) (half q hq)
    exact (h.2.2 A hA).2.2.1 p hmp q hmq hne
  · intro p hp q hq r hr hbad
    have high (v : Feature) (hv : v ∈ defaultSeed C) (hn : v.2.Nonempty) :
        2 * C.length < 3 * support C v := by simpa [hn] using ((mem_seed v).mp hv).2
    have nhp := hbad.2.2.1
    have nhq := hbad.1 ▸ nhp
    have nhr := hbad.2.1 ▸ nhq
    obtain ⟨A, hA, hmp, hmq, hmr⟩ := support_three (high p hp nhp) (high q hq nhq) (high r hr nhr)
    exact (h.2.2 A hA).2.2.2 p hmp q hmq r hmr hbad

end GreedyLoose
