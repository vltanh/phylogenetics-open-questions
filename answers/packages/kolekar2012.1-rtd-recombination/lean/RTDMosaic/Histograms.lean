module

public import RTDMosaic.Greedy

@[expose] public section

namespace RTDMosaic

/-- `prop:formulas` Returns of a constant A word. -/
theorem histogram_a (L k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : ∀ a∈as,k ≤ a) :
    returnHistogram (train L as) (List.replicate k Base.A) = formulaA L k as := by
  have hw : List.replicate k Base.A ≠ [] := by simpa using Nat.ne_of_gt hk
  revert ha
  induction as with
  | nil =>
      intro ha
      simp only [returnHistogram, literalReturns, ite_eq_right hw, starts_a_nil L k hk]
      simp [greedyFrom, returnGaps, formulaA]
  | cons a as ih =>
      intro ha
      have ha₁ := ha a (by simp)
      have ha₂ : ∀ x∈as,k ≤ x := fun x hx => ha x (by simp [hx])
      have hq : 0<a/k := Nat.div_pos ha₁ hk
      cases as with
      | nil =>
          simp only [returnHistogram, literalReturns, ite_eq_right hw,
            List.length_replicate]
          rw [greedy_a_cons L a k [] hk hL ha₁, starts_a_nil L k hk]
          simp [greedyFrom, offset, returns_progression, Multiset.coe_replicate, formulaA]
      | cons b bs =>
          obtain ⟨ps,hps⟩ := greedy_a_head L b k bs hk hL (ha₂ b (by simp))
          have hstep : returnHistogram (train L (a::b::bs)) (List.replicate k Base.A) =
              Multiset.replicate (a/k-1) 0 + {L+a%k} +
                returnHistogram (train L (b::bs)) (List.replicate k Base.A) := by
            simp only [returnHistogram, literalReturns, ite_eq_right hw, List.length_replicate]
            rw [greedy_a_cons L a k (b::bs) hk hL ha₁, hps]
            change (returnGaps k (progression L (a/k) k ++ (L+a+L)::offset (L+a) ps) :
                Multiset ℕ) = _
            rw [histogram_progression_append L (a/k) k (L+a+L) _ hq,
              bridge_a_arithmetic L a k hk ha₁]
            change _ + _ + (returnGaps k (offset (L+a) (L::ps)) : Multiset ℕ) = _
            rw [returnGaps_offset]
          rw [hstep, ih ha₂]
          have hcons (c : ℕ) (l : List ℕ) : (↑(c::l) : Multiset ℕ) = c ::ₘ (l : Multiset ℕ) := rfl
          simp [formulaA, List.dropLast_cons_cons, Multiset.replicate_add,
            add_assoc, add_comm, add_left_comm]
          rw [hcons]
          simp only [Multiset.cons_add, Multiset.add_cons]

/-- `prop:formulas` Returns of a constant C word. -/
theorem histogram_c (L k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : ∀ a∈as,k ≤ a) :
    returnHistogram (train L as) (List.replicate k Base.C) = formulaC L k as := by
  have hw : List.replicate k Base.C ≠ [] := by simpa using Nat.ne_of_gt hk
  have hq : 0<L/k := Nat.div_pos hL hk
  revert ha
  induction as with
  | nil =>
      intro ha
      simp only [returnHistogram, literalReturns, ite_eq_right hw, List.length_replicate]
      rw [starts_c_nil L k hk hL, greedy_interval 0 L k hk hL]
      simp [returns_progression, Multiset.coe_replicate, formulaC]
  | cons a as ih =>
      intro ha
      have ha₁ := ha a (by simp)
      have ha₂ : ∀ x∈as,k ≤ x := fun x hx => ha x (by simp [hx])
      obtain ⟨ps,hps⟩ := greedy_c_head L k as hk hL ha₂
      have hstep : returnHistogram (train L (a::as)) (List.replicate k Base.C) =
          Multiset.replicate (L/k-1) 0 + {a+L%k} +
            returnHistogram (train L as) (List.replicate k Base.C) := by
        simp only [returnHistogram, literalReturns, ite_eq_right hw, List.length_replicate]
        rw [greedy_c_cons L a k as hk hL ha₁, hps]
        change (returnGaps k (progression 0 (L/k) k ++ (L+a)::offset (L+a) ps) :
            Multiset ℕ) = _
        rw [histogram_progression_append 0 (L/k) k (L+a) _ hq]
        simp only [zero_add]
        rw [bridge_c_arithmetic L a k hk hL]
        change _ + _ + (returnGaps k (offset (L+a) (0::ps)) : Multiset ℕ) = _
        rw [returnGaps_offset]
      rw [hstep, ih ha₂]
      have hz : (as.length+1+1)*(L/k-1) = (L/k-1)+(as.length+1)*(L/k-1) := by ring
      simp [formulaC, hz, Multiset.replicate_add, add_assoc, add_comm, add_left_comm]

/-- `prop:formulas` Returns of a word changing from C to A. -/
theorem histogram_ca (L u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : ∀ a∈as,u+v ≤ a) :
    returnHistogram (train L as) (List.replicate u Base.C ++ List.replicate v Base.A) =
      formulaCA L (u+v) as := by
  have hw : List.replicate u Base.C ++ List.replicate v Base.A ≠ [] := by simp; omega
  revert ha
  induction as with
  | nil =>
      intro ha
      simp only [returnHistogram, literalReturns, ite_eq_right hw, starts_ca_nil L u v hv]
      simp [greedyFrom, returnGaps, formulaCA]
  | cons a as ih =>
      intro ha
      have ha₁ := ha a (by simp)
      have ha₂ : ∀ x∈as,u+v ≤ x := fun x hx => ha x (by simp [hx])
      cases as with
      | nil =>
          simp only [returnHistogram, literalReturns, ite_eq_right hw,
            List.length_append, List.length_replicate]
          rw [greedy_ca_eq L u v [a] hu hv hL ha,
            starts_ca_cons L a u v [] hu hv hL ha₁, starts_ca_nil L u v hv]
          simp [offset, returnGaps, formulaCA]
      | cons b bs =>
          have hstep : returnHistogram (train L (a::b::bs))
              (List.replicate u Base.C ++ List.replicate v Base.A) =
              {a+L-(u+v)} + returnHistogram (train L (b::bs))
                (List.replicate u Base.C ++ List.replicate v Base.A) := by
            simp only [returnHistogram, literalReturns, ite_eq_right hw,
              List.length_append, List.length_replicate]
            rw [greedy_ca_eq L u v (a::b::bs) hu hv hL ha,
              greedy_ca_eq L u v (b::bs) hu hv hL ha₂,
              starts_ca_cons L a u v (b::bs) hu hv hL ha₁,
              starts_ca_cons L b u v bs hu hv hL (ha₂ b (by simp))]
            simp only [List.singleton_append]
            rw [returns_prepend_offset]
            have he : L+a+(L-u)-((L-u)+(u+v)) = a+L-(u+v) := by omega
            simp [he]
          rw [hstep, ih ha₂]
          simp [formulaCA, List.dropLast_cons_cons]

/-- `prop:formulas` Returns of a word changing from A to C. -/
theorem histogram_ac (L u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : ∀ a∈as,u+v ≤ a) :
    returnHistogram (train L as) (List.replicate u Base.A ++ List.replicate v Base.C) =
      formulaAC L (u+v) as := by
  have hw : List.replicate u Base.A ++ List.replicate v Base.C ≠ [] := by simp; omega
  revert ha
  induction as with
  | nil =>
      intro ha
      simp only [returnHistogram, literalReturns, ite_eq_right hw, starts_ac_nil L u v hu]
      simp [greedyFrom, returnGaps, formulaAC]
  | cons a as ih =>
      intro ha
      have ha₁ := ha a (by simp)
      have ha₂ : ∀ x∈as,u+v ≤ x := fun x hx => ha x (by simp [hx])
      cases as with
      | nil =>
          simp only [returnHistogram, literalReturns, ite_eq_right hw,
            List.length_append, List.length_replicate]
          rw [greedy_ac_eq L u v [a] hu hv hL ha,
            starts_ac_cons L a u v [] hu hv hL ha₁, starts_ac_nil L u v hu]
          simp [offset, returnGaps, formulaAC]
      | cons b bs =>
          have hstep : returnHistogram (train L (a::b::bs))
              (List.replicate u Base.A ++ List.replicate v Base.C) =
              {b+L-(u+v)} + returnHistogram (train L (b::bs))
                (List.replicate u Base.A ++ List.replicate v Base.C) := by
            simp only [returnHistogram, literalReturns, ite_eq_right hw,
              List.length_append, List.length_replicate]
            rw [greedy_ac_eq L u v (a::b::bs) hu hv hL ha,
              greedy_ac_eq L u v (b::bs) hu hv hL ha₂,
              starts_ac_cons L a u v (b::bs) hu hv hL ha₁,
              starts_ac_cons L b u v bs hu hv hL (ha₂ b (by simp))]
            simp only [List.singleton_append]
            rw [returns_prepend_offset]
            have he : L+a+(L+b-u)-((L+a-u)+(u+v)) = b+L-(u+v) := by omega
            simp [he]
          rw [hstep, ih ha₂]
          simp [formulaAC]

/-- `prop:formulas` A short word of any other shape has no returns. -/
theorem histogram_other (L : ℕ) (as : List ℕ) (w : DNA)
    (hw : w ≠ []) (hL : w.length ≤ L) (ha : ∀ a∈as,w.length ≤ a)
    (hnot : ¬simpleWord w) : returnHistogram (train L as) w = 0 := by
  simp [returnHistogram, literalReturns, hw,
    nonsimple_has_no_literal_occurrence L as w hw hL ha hnot, greedyFrom, returnGaps]

end RTDMosaic
