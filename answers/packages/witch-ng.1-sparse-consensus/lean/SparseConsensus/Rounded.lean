module
public import SparseConsensus.Main

@[expose] public noncomputable section

open scoped Classical

namespace SparseConsensus

theorem effective_dense (E : Finset Point) (step : Extension) (I J : ℕ) :
    denseScore E (effectiveWeight E step) I J = extendedDense E step I J := by
  induction I generalizing J with
  | zero => simp [denseScore, extendedDense]
  | succ I ih =>
    induction J with
    | zero => simp [denseScore, extendedDense]
    | succ J jh =>
      rw [denseScore, extendedDense, ih (J + 1), jh, ih J]
      simp [effectiveWeight]

theorem effective_endpoint (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (p : Point) :
    extendedLabel E step p = endpointScore E (effectiveWeight E step) p := by
  induction p using extendedLabel.induct E with
  | case1 p ih =>
    rw [extendedLabel, endpointScore_eq]
    have eq : (predecessors E p).attach.toList.map (fun q => extendedLabel E step q.val) =
        predLabels E (endpointScore E (effectiveWeight E step)) p := by
      exact List.map_congr_left fun q _ => ih q
    rw [eq]
    have box : maxList (predLabels E (endpointScore E (effectiveWeight E step)) p) =
        extendedDense E step (p.1 - 1) (p.2 - 1) := by
      rw [← effective_dense, ← sparse_dense_value E _ hpos]
      apply maxList_eq_of_mem_iff
      intro v
      rw [mem_predLabels, mem_boxLabels]
      constructor <;> rintro ⟨q, hq, hb, hv⟩ <;>
        have hh := hpos q hq <;> exact ⟨q, hq, by simp only [InBox, Before] at *; omega, hv⟩
    rw [box]
    simp [effectiveWeight]

theorem extended_equal (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    extendedBox E step I J = extendedDense E step I J := by
  unfold extendedBox
  rw [funext (effective_endpoint E step hpos)]
  exact (sparse_dense_value E _ hpos I J).trans (effective_dense E step I J)

private theorem trace_transfer (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (I J : ℕ) (l : List Point) :
    ExtendedTrace E step I J l ↔ SparseTrace E (effectiveWeight E step) I J l := by
  have eq (i j : ℕ) : extendedBox E step i j =
      rectangleScore E (effectiveWeight E step) i j := by
    unfold extendedBox rectangleScore
    rw [funext (effective_endpoint E step hpos)]
  constructor
  · intro h
    induction h with
    | empty hz => exact .empty (by rwa [← eq])
    | take hv hp _ ih =>
      rw [eq] at hv
      rw [eq, funext (effective_endpoint E step hpos)] at hp
      exact .step hv hp ih
  · intro h
    induction h with
    | empty hz => exact .empty (by rwa [eq])
    | step hv hp _ ih =>
      refine .take (by rwa [eq]) ?_ ih
      rw [eq, funext (effective_endpoint E step hpos)]
      exact hp

theorem extended_diagonal (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (I J : ℕ) :
    (I + 1, J + 1) ∈ Maximizers E (effectiveWeight E step) (I + 1) (J + 1) ↔
      (I + 1, J + 1) ∈ E ∧ step (I + 1, J + 1) (extendedDense E step I J) =
        extendedDense E step (I + 1) (J + 1) := by
  rw [diagonal_guard E _ hpos, effective_dense, effective_dense]
  simp [effectiveWeight]

theorem extended_up (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (I J : ℕ)
    (hv : 0 < extendedDense E step (I + 1) (J + 1)) :
    (∃ p, Eligible (Maximizers E (effectiveWeight E step) (I + 1) (J + 1)) I (J + 1) p) ↔
      extendedDense E step I (J + 1) = extendedDense E step (I + 1) (J + 1) := by
  rw [← effective_dense] at hv
  rw [up_guard E _ hpos I J hv, effective_dense, effective_dense]

private theorem first_numeric (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) {I J : ℕ} {p : Point} {S : Set Point}
    (h : DenseFirst S I J p)
    (he : S = Maximizers E (effectiveWeight E step) I J)
    (hv : 0 < extendedDense E step I J) :
    numericTrace E step I J = p :: numericTrace E step (p.1 - 1) (p.2 - 1) := by
  let w := effectiveWeight E step
  have box (a b : ℕ) : rectangleScore E w a b = extendedDense E step a b :=
    (sparse_dense_value E w hpos a b).trans (effective_dense E step a b)
  have keep (i j a b : ℕ) (hs : S = Maximizers E w i j)
      (hd : extendedDense E step a b = extendedDense E step i j) :
      S = Maximizers E w a b := by
    rw [hs]
    simp only [Maximizers, box, hd]
  induction h with
  | @diagonal i j hd =>
    have test := (extended_diagonal E step hpos i j).mp (he ▸ hd)
    rw [numericTrace, ite_eq_right hv.ne', ite_eq_left test]
    simp
  | @up i j p hd hu _ ih =>
    have no := mt (extended_diagonal E step hpos i j).mpr (by rwa [← he])
    have eq := (extended_up E step hpos i j hv).mp (by rwa [← he])
    rw [numericTrace, ite_eq_right hv.ne', ite_eq_right no, ite_eq_left eq]
    exact ih (keep _ _ _ _ he eq) (eq.symm ▸ hv)
  | @left i j p hd hu hl ih =>
    have no := mt (extended_diagonal E step hpos i j).mpr (by rwa [← he])
    have neq := mt (extended_up E step hpos i j hv).mpr (by rwa [← he])
    rw [numericTrace, ite_eq_right hv.ne', ite_eq_right no, ite_eq_right neq]
    have hsel := (dense_first_preferred hl).1
    have hp : p ∈ Maximizers E w (i + 1) (j + 1) := he ▸ hsel.1
    have eq : extendedDense E step (i + 1) j = extendedDense E step (i + 1) (j + 1) := by
      rw [← box, ← box]
      apply le_antisymm (rectangle_mono le_rfl (Nat.le_succ _))
      exact hp.2 ▸ endpoint_le_rectangle (w := w) hp.1 hsel.2
    exact ih (keep _ _ _ _ he eq) (eq.symm ▸ hv)

theorem extended_trace (E : Finset Point) (step : Extension) (hpos : PositiveCoordinates E)
    (I J : ℕ) (l : List Point) :
    ExtendedTrace E step I J l ↔ numericTrace E step I J = l := by
  have calcTrace (i j : ℕ) (r : List Point) (h : SparseTrace E (effectiveWeight E step) i j r) :
      numericTrace E step i j = r := by
    induction h with
    | @empty i j hz =>
      rw [sparse_dense_value E _ hpos, effective_dense] at hz
      cases i with
      | zero => simp [numericTrace]
      | succ i =>
        cases j with
        | zero => simp [numericTrace]
        | succ j => rw [numericTrace, ite_eq_left hz]
    | @step i j p tail hv hp _ ih =>
      rw [sparse_dense_value E _ hpos, effective_dense] at hv
      have hm : ∀ q ∈ Maximizers E (effectiveWeight E step) i j, 0 < q.1 ∧ 0 < q.2 :=
        fun q hq => hpos q hq.1
      have h := (dense_first_iff_preferred _ hm i j p).mpr hp
      rw [first_numeric E step hpos h rfl hv, ih]
  rw [trace_transfer E step hpos]
  constructor
  · exact calcTrace I J l
  · intro eq
    obtain ⟨r, hr⟩ := sparse_trace_exists E (effectiveWeight E step) hpos I J
    rw [← eq, calcTrace I J r hr]
    exact hr

theorem extended_attains (E : Finset Point) (step : Extension) (hpos : PositiveCoordinates E)
    (I J : ℕ) (l : List Point) (h : ExtendedTrace E step I J l) :
    Admissible E I J l ∧ foldedScore step l = extendedDense E step I J := by
  refine ⟨(sparse_trace_optimal hpos ((trace_transfer E step hpos I J l).mp h)).1, ?_⟩
  induction h with
  | empty hz =>
    rw [extended_equal E step hpos] at hz
    exact hz.symm
  | @take i j p tail _ hp _ ih =>
    have hlabel : extendedLabel E step p = extendedBox E step i j := hp.1.1.2
    have hcoord := hpos p hp.1.1.1
    have hp1 : p.1 - 1 + 1 = p.1 := by omega
    have hp2 : p.2 - 1 + 1 = p.2 := by omega
    have ep := corner_endpoint E (effectiveWeight E step) (p.1 - 1) (p.2 - 1)
    rw [hp1, hp2, Prod.mk.eta, sparse_dense_value E _ hpos, effective_dense] at ep
    rw [foldedScore, ih, ← extended_equal E step hpos i j, ← hlabel,
      effective_endpoint E step hpos, ep]
    simp [effectiveWeight]

private theorem folded_le {E : Finset Point} {step : Extension}
    (hm : ∀ p ∈ E, Monotone (step p)) {l : List Point} (h : IsChain E l) :
    ∀ p tail, l = p :: tail → foldedScore step l ≤ extendedLabel E step p := by
  induction h with
  | nil => intro p tail heq; cases heq
  | @singleton p hp =>
    intro q tail heq
    cases heq
    rw [extendedLabel, foldedScore, foldedScore]
    exact hm p hp (maxList_nonneg _)
  | @extend p q tail hp hb hc ih =>
    intro a rest heq
    cases heq
    rw [extendedLabel, foldedScore]
    apply hm p hp
    refine le_trans (ih q tail rfl) (le_maxList_of_mem ?_)
    exact mem_predLabels.mpr ⟨q, chain_head_mem hc, hb, rfl⟩

theorem extended_optimal (E : Finset Point) (step : Extension)
    (hpos : PositiveCoordinates E) (hm : ∀ p ∈ E, Monotone (step p)) (I J : ℕ) :
    IsGreatest {v : ℚ | ∃ l, Admissible E I J l ∧ foldedScore step l = v}
      (extendedDense E step I J) := by
  constructor
  · have ht := (extended_trace E step hpos I J _).mpr rfl
    exact ⟨_, extended_attains E step hpos I J _ ht⟩
  · rintro v ⟨l, hl, rfl⟩
    rw [← extended_equal E step hpos]
    cases l with
    | nil => exact maxList_nonneg _
    | cons p tail =>
      refine le_trans (folded_le hm hl.1 p tail rfl) (le_maxList_of_mem ?_)
      exact mem_boxLabels.mpr ⟨p, chain_head_mem hl.1, hl.2 p (by simp), rfl⟩

theorem support_bound (alignments : Finset ℕ) (pairs : ℕ → Finset Point)
    (E : Finset Point) (n m : ℕ)
    (hc : E ⊆ alignments.biUnion pairs)
    (hr : ∀ i ∈ alignments, (pairs i).card ≤ n)
    (hs : ∀ i ∈ alignments, (pairs i).card ≤ m) :
    E.card ≤ ∑ i ∈ alignments, (pairs i).card ∧
    (∑ i ∈ alignments, (pairs i).card) ≤ alignments.card * min n m := by
  constructor
  · exact (Finset.card_le_card hc).trans Finset.card_biUnion_le
  · simpa using Finset.sum_le_sum
      (s := alignments) (fun i hi => le_min (hr i hi) (hs i hi))

private theorem chain_size {E : Finset Point} {l : List Point} (h : IsChain E l)
    (hpos : PositiveCoordinates E) :
    ∀ p tail, l = p :: tail → l.length ≤ p.1 ∧ l.length ≤ p.2 := by
  induction h with
  | nil => intro p tail heq; cases heq
  | @singleton p hp =>
    intro q tail heq
    cases heq
    exact hpos p hp
  | @extend p q tail hp hb hc ih =>
    intro a rest heq
    cases heq
    obtain ⟨hi,hj⟩ := ih q tail rfl
    exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt hi hb.1), Nat.succ_le_of_lt (lt_of_le_of_lt hj hb.2)⟩

theorem trace_length (E : Finset Point) (hpos : PositiveCoordinates E)
    (I J : ℕ) (l : List Point) (h : Admissible E I J l) :
    l.length ≤ min I J := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons p t =>
    have hb := h.2 p (by simp)
    have hs := chain_size h.1 hpos p t rfl
    exact le_min (hs.1.trans hb.1) (hs.2.trans hb.2)

private theorem weight_diff (E : Finset Point) (w v : Point → ℚ) (ε : ℚ)
    (hd : ∀ p ∈ E, |w p - v p| ≤ ε) (l : List Point) (hl : ∀ p ∈ l, p ∈ E) :
    |chainWeight w l - chainWeight v l| ≤ (l.length : ℚ) * ε := by
  induction l with
  | nil => simp [chainWeight]
  | cons p t ih =>
    have hb := ih (fun q hq => hl q (by simp [hq]))
    have hp := hd p (hl p (by simp))
    simp only [chainWeight, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at *
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hp hb).trans (by linarith))

theorem extension_regret (E : Finset Point) (step : Extension) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (ε : ℚ) (he : 0 ≤ ε)
    (herr : ∀ p ∈ E, |effectiveWeight E step p - w p| ≤ ε)
    (I J : ℕ) (l : List Point) (hl : ExtendedTrace E step I J l) :
    denseScore E w I J - chainWeight w l ≤
      2 * (min I J : ℕ) * ε := by
  let v := effectiveWeight E step
  have bound (a : List Point) (ha : Admissible E I J a) :
      |chainWeight v a - chainWeight w a| ≤ (min I J : ℕ) * ε := by
    have hm : ∀ p ∈ a, p ∈ E := by
      have hh := ha.1
      clear ha
      induction hh with
      | nil => simp
      | singleton hp => simpa
      | extend hp _ _ ih =>
        intro p h
        rcases List.mem_cons.mp h with rfl | ht
        · exact hp
        · exact ih p ht
    exact (weight_diff E v w ε herr a hm).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast trace_length E hpos I J a ha) he)
  obtain ⟨a, ha, heq⟩ := (consensus_correct E w hpos I J).1
  obtain ⟨hf, hfval⟩ := sparse_trace_optimal hpos ((trace_transfer E step hpos I J l).mp hl)
  have hv := (rectangle_optimal E v I J).2 (show chainWeight v a ∈ _ from ⟨a, ha, rfl⟩)
  have hlval : chainWeight v l = rectangleScore E v I J := hfval
  have h1 := (abs_le.mp (bound a ha)).1
  have h2 := (abs_le.mp (bound l hf)).2
  linarith

end SparseConsensus

end
