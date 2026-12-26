import NJRadius.Certificates

namespace NJRadius

private theorem traceRows_append {n : ℕ} (s : State n) (prefixTrace suffixTrace : Trace) :
    traceRows s (prefixTrace ++ suffixTrace) =
      traceRows s prefixTrace ++ traceRows (prefixTrace.foldl reduce s) suffixTrace := by
  induction prefixTrace generalizing s with
  | nil => simp [traceRows]
  | cons p tail ih => simp [traceRows, ih, List.append_assoc]

private def formOnRows {n : ℕ} (rows : List (Vec n)) (w : Weights) : Vec n :=
  fun k => -∑ j ∈ Finset.range rows.length, weightAt w j * (rows.getD j 0) k

private theorem certificateForm_eq_formOnRows (n : ℕ) (h : Trace) (w : Weights) :
    certificateForm n h w = formOnRows (traceRows (initialState n) h) w := by
  funext k
  unfold certificateForm formOnRows
  congr 1
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp only [dite_eq_left hj', List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj', Option.getD_some]
  rfl

private theorem formOnRows_append {n : ℕ} (rows moreRows : List (Vec n)) (w : Weights)
    (hzero : ∀ j, rows.length ≤ j → weightAt w j = 0) :
    formOnRows (rows ++ moreRows) w = formOnRows rows w := by
  funext k
  unfold formOnRows
  simp only [List.length_append, Finset.sum_range_add]
  have htail : (∑ j ∈ Finset.range moreRows.length,
      weightAt w (rows.length + j) * ((rows ++ moreRows).getD (rows.length + j) 0) k) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hzero _ (by omega), zero_mul]
  rw [htail, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hj'' : j < (rows ++ moreRows).length := by simp; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
    List.getElem?_eq_getElem hj'', Option.getD_some, List.getElem_append_left hj']

private theorem extendCertificate {n : ℕ} {splits : List ℕ} {r : ℚ}
    {prefixTrace suffixTrace : Trace} {w : Weights}
    (hzero : ∀ j, (traceRows (initialState n) prefixTrace).length ≤ j → weightAt w j = 0)
    (h : Certificate n splits r prefixTrace w) :
    Certificate n splits r (prefixTrace ++ suffixTrace) w := by
  have he : certificateForm n (prefixTrace ++ suffixTrace) w = certificateForm n prefixTrace w := by
    simp only [certificateForm_eq_formOnRows, traceRows_append]
    exact formOnRows_append _ _ _ hzero
  unfold Certificate at h ⊢
  simp only [he]
  refine ⟨?_, h.2⟩
  intro j
  by_cases hlt : j.val < (traceRows (initialState n) prefixTrace).length
  · exact h.1 ⟨j.val, hlt⟩
  · rw [hzero _ (Nat.le_of_not_gt hlt)]

/-- A checked certificate can be shared by all traces beginning at the same
sequence of joins if every nonzero input weight belongs to those joins. -/
structure CertifiedPrefix (n : ℕ) (splits : List ℕ) (r : ℚ) where
  trace : Trace
  weights : Weights
  supported : ∀ entry ∈ weights, entry.1 < (traceRows (initialState n) trace).length
  certificate : Certificate n splits r trace weights

private theorem weightAt_eq_zero_of_supported {w : Weights} {bound j : ℕ}
    (h : ∀ entry ∈ w, entry.1 < bound) (hj : bound ≤ j) :
    weightAt w j = 0 := by
  unfold weightAt
  have he : w.filter (fun entry => decide (entry.1 = j)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro entry hm
    have hi := h entry hm
    simp only [decide_eq_true_eq]
    omega
  rw [he]
  rfl

/-- The certificate only needs the prefix through its last weighted row. -/
def certificatePrefixLength (n : ℕ) (w : Weights) : ℕ :=
  let bound := (w.map fun entry => entry.1 + 1).foldl max 0
  let firstRows := (pairs n).length
  if bound ≤ firstRows then 1
  else if bound ≤ firstRows + (pairs (n - 1)).length then 2
  else 3

def prefixKeys {n : ℕ} {splits : List ℕ} {r : ℚ}
    (known : List (CertifiedPrefix n splits r)) : List (Trace × Weights) :=
  known.map fun c => (c.trace, c.weights)

def checkTracePrefix (n : ℕ) (splits : List ℕ) (witnesses : List Weights)
    (keys : List (Trace × Weights)) (p : Trace × ℕ) : Bool :=
  let w := witnesses.getD p.2 []
  decide (correct n splits p.1 ∨ (p.1.take (certificatePrefixLength n w), w) ∈ keys)

theorem coverageFromPrefixes (n fuel : ℕ) (splits : List ℕ) (r : ℚ)
    (codes : List ℕ) (witnesses : List Weights)
    (known : List (CertifiedPrefix n splits r))
    (hlength : (allTraces n fuel).length = codes.length)
    (hcheck : ((allTraces n fuel).zip codes).all
      (checkTracePrefix n splits witnesses (prefixKeys known)) = true) :
    ∀ i : Fin (allTraces n fuel).length,
      correct n splits ((allTraces n fuel)[i]) ∨
      Certificate n splits r ((allTraces n fuel)[i]) (witnesses.getD (codes.getD i 0) []) := by
  intro i
  change correct n splits ((allTraces n fuel)[i.val]) ∨
    Certificate n splits r ((allTraces n fuel)[i.val]) (witnesses.getD (codes.getD i 0) [])
  have hcode : i.val < codes.length := hlength ▸ i.isLt
  have hzip : i.val < ((allTraces n fuel).zip codes).length := by
    rw [List.length_zip, ← hlength, min_self]
    exact i.isLt
  have hmem : ((allTraces n fuel)[i.val], codes[i.val]) ∈ (allTraces n fuel).zip codes :=
    List.mem_of_getElem (List.getElem_zip (h := hzip))
  have hchecked := List.all_eq_true.mp hcheck _ hmem
  let w := witnesses.getD (codes.getD i 0) []
  have he : codes.getD i.val 0 = codes[i.val] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcode]
  have hc : correct n splits ((allTraces n fuel)[i.val]) ∨
      (((allTraces n fuel)[i.val]).take (certificatePrefixLength n w), w) ∈ prefixKeys known := by
    simpa only [w, he, checkTracePrefix, decide_eq_true_eq] using hchecked
  rcases hc with h | h
  · exact Or.inl h
  · obtain ⟨c, _, hc⟩ := List.mem_map.mp h
    have ht := congrArg Prod.fst hc
    have hw := congrArg Prod.snd hc
    dsimp at ht hw
    apply Or.inr
    have hp : Certificate n splits r
        (c.trace ++ ((allTraces n fuel)[i.val]).drop (certificatePrefixLength n w)) c.weights :=
      extendCertificate (fun j hj => weightAt_eq_zero_of_supported c.supported hj) c.certificate
    rw [ht, List.take_append_drop, hw] at hp
    exact hp

end NJRadius
