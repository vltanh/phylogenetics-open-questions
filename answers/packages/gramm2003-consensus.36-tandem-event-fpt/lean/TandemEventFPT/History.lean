module

public import TandemEventFPT.Core

public section

namespace TandemEventFPT

private abbrev replayFrom (B : ℕ) (h : PartialHistory) (events : List Event) :=
  events.foldlM (extend B) h

private theorem extend_conditions {B : ℕ} {h h' : PartialHistory} {e : Event}
    (he : extend B h e = some h') :
    0 < e.width ∧ e.width ≤ B ∧ e.start + e.width ≤ h.living.length := by
  unfold extend at he
  split at he
  · contradiction
  · omega

private theorem extent {B : ℕ} {h h' : PartialHistory} {e : Event}
    (he : extend B h e = some h') : h'.living.length = h.living.length + e.width := by
  have hsize := (extend_conditions he).2.2
  unfold extend at he
  split at he
  · contradiction
  · simp at he
    subst h'
    simp [List.length_take, List.length_drop, Nat.min_eq_left (by omega : e.start ≤ h.living.length)]
    omega

private theorem replayFrom_sizes {B : ℕ} {h h' : PartialHistory} {events : List Event}
    (he : replayFrom B h events = some h') :
    h.living.length ≤ h'.living.length ∧
      h'.living.length ≤ h.living.length * 2 ^ events.length ∧
      (events ≠ [] → h.living.length < h'.living.length) := by
  induction events generalizing h with
  | nil =>
    simp at he
    subst h'
    simp
  | cons e es ih =>
    cases hx : extend B h e with
    | none => simp [List.foldlM_cons, hx] at he
    | some next =>
      have htail : replayFrom B next es = some h' := by simpa [List.foldlM_cons, hx] using he
      have hs := ih htail
      have hv := extend_conditions hx
      have hlen := extent hx
      have hgrow : h.living.length < next.living.length := by omega
      have htwo : next.living.length ≤ 2 * h.living.length := by omega
      refine ⟨hgrow.le.trans hs.1, ?_, fun _ => hgrow.trans_le hs.1⟩
      rw [List.length_cons, pow_succ, ← mul_assoc]
      calc
        _ ≤ next.living.length * 2 ^ es.length := hs.2.1
        _ ≤ (2 * h.living.length) * 2 ^ es.length := Nat.mul_le_mul_right _ htwo
        _ = _ := by ring

private theorem choices_iff (live B : ℕ) (e : Event) :
    e ∈ eventChoices live B ↔ 0 < e.width ∧ e.width ≤ B ∧ e.start + e.width ≤ live := by
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨i, hi, hs⟩
    rcases List.mem_map.mp hs with ⟨w, hw, rfl⟩
    simp only [List.mem_range, lt_min_iff] at hi hw
    simp only
    omega
  · intro h
    refine List.mem_flatMap.mpr ⟨e.start, List.mem_range.mpr (by omega), ?_⟩
    apply List.mem_map.mpr
    refine ⟨e.width - 1, List.mem_range.mpr ?_, ?_⟩
    · rw [lt_min_iff]
      omega
    · obtain ⟨start, width⟩ := e
      have hw : width - 1 + 1 = width := by
        change 0 < width ∧ width ≤ B ∧ start + width ≤ live at h
        omega
      simp [hw]

private theorem search_spec (n B k : ℕ) (h result : PartialHistory) :
    result ∈ search n B k h ↔ ∃ events : List Event,
      events.length ≤ k ∧ replayFrom B h events = some result ∧ result.living.length = n := by
  induction k generalizing h with
  | zero =>
    simp [search]
    constructor
    · rintro ⟨he, rfl⟩
      exact ⟨rfl, he⟩
    · rintro ⟨rfl, he⟩
      exact ⟨he, rfl⟩
  | succ k ih =>
    by_cases ht : h.living.length = n
    · simp only [search, ht, ite_true, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨[], by simp, rfl, ht⟩
      · rintro ⟨es, _, hr, he⟩
        have hnil : es = [] := by
          by_contra hn
          have hv := (replayFrom_sizes hr).2.2 hn
          omega
        simpa only [hnil, replayFrom, List.foldlM_nil, pure, Option.some.injEq] using hr.symm
    · by_cases ht' : n < h.living.length
      · simp only [search, ht, ht', ite_false, ite_true, List.not_mem_nil, false_iff]
        rintro ⟨es, _, hr, he⟩
        have hv := (replayFrom_sizes hr).1
        omega
      · simp only [search, ht, ht', ite_false, List.mem_flatMap]
        constructor
        · rintro ⟨e, _, he⟩
          cases hstep : extend B h e with
          | none => simp [hstep] at he
          | some next =>
            rw [hstep, ih] at he
            rcases he with ⟨es, hk, hr, hn⟩
            refine ⟨e :: es, by simpa using hk, ?_, hn⟩
            simp [List.foldlM_cons, hstep, hr]
        · rintro ⟨es, hk, hr, hn⟩
          cases es with
          | nil =>
            simp at hr
            subst h
            exact (ht hn).elim
          | cons e es =>
            cases hstep : extend B h e with
            | none => simp [List.foldlM_cons, hstep] at hr
            | some next =>
              refine ⟨e, (choices_iff _ _ _).2 (extend_conditions hstep), ?_⟩
              rw [hstep, ih]
              exact ⟨es, by simpa using hk, by simpa [List.foldlM_cons, hstep] using hr, hn⟩

/-- The search enumerates precisely the histories reached by admissible bounded schedules. -/
theorem schedule_enumeration {n k blockBound : ℕ} (history : PartialHistory) :
    history ∈ histories n k blockBound ↔
      ∃ events : List Event, events.length ≤ k ∧ replay blockBound events = some history ∧
        history.living.length = n := search_spec n blockBound k initial history

/-- Summing site costs before or after edge costs gives the same total. -/
theorem site_edge_sum {length : ℕ} {alphabet : Type} (history : PartialHistory)
    (label : ℕ → Word length alphabet) (cost : Fin length → alphabet → alphabet → ℕ)
    (charge : ℕ → ℕ) :
    labeledSiteTotal history label cost charge =
      (history.events.map fun event => charge event.width).sum +
        ∑ p : Fin length, (history.edges.map fun edge => cost p (label edge.1 p) (label edge.2 p)).sum := by
  unfold labeledSiteTotal
  congr 1
  induction history.edges with
  | nil => simp
  | cons edge edges ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- A history of `k` or fewer events has at most `2^k` living copies. -/
theorem copy_count {n k blockBound : ℕ} {history : PartialHistory}
    (valid : history ∈ histories n k blockBound) : n ≤ 2 ^ k := by
  obtain ⟨events, hk, he, hs⟩ := (schedule_enumeration history).1 valid
  have h := (replayFrom_sizes he).2.1
  rw [hs] at h
  exact (by simpa [initial] using h : n ≤ 2 ^ events.length).trans (Nat.pow_le_pow_right (by omega) hk)

private theorem choices_count (live B : ℕ) : (eventChoices live B).length ≤ live ^ 2 := by
  unfold eventChoices
  rw [List.length_flatMap]
  calc
    _ ≤ ((List.range live).map (fun _ => live)).sum := by
      apply List.sum_le_sum
      simp only [List.length_map, List.length_range]
      intro i _
      exact (min_le_right _ _).trans (Nat.sub_le _ _)
    _ = live ^ 2 := by simp [List.map_const', List.sum_replicate, pow_two]

private theorem search_count (n B k depth : ℕ) (h : PartialHistory)
    (hsize : h.living.length ≤ 2 ^ depth) :
    (search n B k h).length ≤ (k + 1) * 2 ^ (k * (2 * depth + (k - 1))) := by
  induction k generalizing depth h with
  | zero => simp [search]; split <;> simp
  | succ k ih =>
    simp only [search]
    split
    · simp only [List.length_cons, List.length_nil, zero_add]
      exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
    · split
      · simp
      · rw [List.length_flatMap]
        have hbound : (eventChoices h.living.length B).length ≤ 2 ^ (2 * depth) := by
          calc
            _ ≤ h.living.length ^ 2 := choices_count _ _
            _ ≤ (2^depth)^2 := Nat.pow_le_pow_left hsize _
            _ = _ := by rw [← pow_mul, mul_comm depth 2]
        let unit := (k + 1) * 2 ^ (k * (2 * (depth + 1) + (k - 1)))
        calc
          _ ≤ ((eventChoices h.living.length B).map (fun _ => unit)).sum := by
            apply List.sum_le_sum
            intro e _
            cases he : extend B h e with
            | none => simp
            | some next =>
              apply ih (depth + 1) next
              have ht := (extend_conditions he).2.2
              have hs := extent he
              rw [pow_succ]
              omega
          _ = (eventChoices h.living.length B).length * unit := by
            simp [List.map_const', List.sum_replicate]
          _ ≤ 2 ^ (2 * depth) * unit := Nat.mul_le_mul_right unit hbound
          _ = (k + 1) * 2 ^ ((k + 1) * (2 * depth + k)) := by
            unfold unit
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * depth)) (k + 1), Nat.mul_assoc, ← pow_add]
            congr 2
            cases k with
            | zero => simp
            | succ k => simp; ring
          _ ≤ _ := by simp

/-- A quadratic-in-budget exponent bounds the number of enumerated histories. -/
theorem history_count (n k blockBound : ℕ) :
    (histories n k blockBound).length ≤ (k + 1) * 2 ^ (k * (k - 1)) := by
  simpa [initial, histories] using search_count n blockBound k 0 initial (by simp [initial])

private def firstEvent : Event := ⟨0, 1⟩
private def rightEvent : Event := ⟨1, 1⟩
private def firstHistory : PartialHistory := ⟨[1, 2], [(0, 1), (0, 2)], 3, [firstEvent]⟩
private def leftThree : PartialHistory :=
  ⟨[3, 4, 2], [(0, 1), (0, 2), (1, 3), (1, 4)], 5, [firstEvent, firstEvent]⟩
private def rightThree : PartialHistory :=
  ⟨[1, 3, 4], [(0, 1), (0, 2), (2, 3), (2, 4)], 5, [firstEvent, rightEvent]⟩

private theorem history_three_cases {events : List Event} {history : PartialHistory}
    (hk : events.length ≤ 2) (hr : replay 1 events = some history) (hn : history.living.length = 3) :
    history = leftThree ∨ history = rightThree := by
  cases events with
  | nil =>
    change some initial = some history at hr
    cases hr
    simp [initial] at hn
  | cons first rest =>
    change replayFrom 1 initial (first :: rest) = some history at hr
    cases hfirst : extend 1 initial first with
    | none => simp [List.foldlM_cons, hfirst] at hr
    | some lone =>
      have hf : first = firstEvent := by
        have h := extend_conditions hfirst
        change 0 < first.width ∧ first.width ≤ 1 ∧ first.start + first.width ≤ 1 at h
        cases first
        simp only [firstEvent] at *
        congr 1 <;> omega
      subst first
      have hfirst' : extend 1 initial firstEvent = some firstHistory := rfl
      rw [hfirst'] at hfirst
      cases hfirst
      cases rest with
      | nil =>
        simp [List.foldlM_cons, hfirst'] at hr
        subst history
        simp [firstHistory] at hn
      | cons second tail =>
        have htail : tail = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at hk
          omega
        subst tail
        have hstep : extend 1 firstHistory second = some history := by
          simpa [List.foldlM_cons, hfirst'] using hr
        have hs := extend_conditions hstep
        change 0 < second.width ∧ second.width ≤ 1 ∧ second.start + second.width ≤ 2 at hs
        have casesSecond : second = firstEvent ∨ second = rightEvent := by
          obtain ⟨start, width⟩ := second
          have hw : width = 1 := by change 0 < width ∧ width ≤ 1 ∧ _ at hs; omega
          have hst : start = 0 ∨ start = 1 := by
            change 0 < width ∧ width ≤ 1 ∧ start + width ≤ 2 at hs
            omega
          rcases hst with h | h <;> simp [firstEvent, rightEvent, hw, h]
        rcases casesSecond with hf | hf
        · subst second
          have hcorrect : extend 1 firstHistory firstEvent = some leftThree := rfl
          exact Or.inl (Option.some.inj (hstep.symm.trans hcorrect))
        · subst second
          have hcorrect : extend 1 firstHistory rightEvent = some rightThree := rfl
          exact Or.inr (Option.some.inj (hstep.symm.trans hcorrect))

/-- Under a metric, three singleton copies reduce to finding a center for their words. -/
theorem three_leaf_median {alphabet : Type} (distance : alphabet → alphabet → ℕ)
    (zero : ∀ x, distance x x = 0) (symm : ∀ x y, distance x y = distance y x)
    (triangle : ∀ x y z, distance x z ≤ distance x y + distance y z)
    (observed : Fin 3 → alphabet) (threshold : ℕ) :
    feasible 2 1 (fun i (_ : Fin 1) => observed i)
      (fun x y => distance (x 0) (y 0)) (fun _ => 0) threshold ↔
      ∃ center, ∑ i : Fin 3, distance center (observed i) ≤ threshold := by
  constructor
  · rintro ⟨events, history, label, hk, hr, hn, hf, hc⟩
    rcases history_three_cases hk hr hn with left | right
    · subst history
      have h0 : label 3 0 = observed 0 := by
        have ht : label 3 = fun _ => observed 0 := by simpa [leftThree] using hf 0
        exact congrFun ht 0
      have h1 : label 4 0 = observed 1 := by
        have ht : label 4 = fun _ => observed 1 := by simpa [leftThree] using hf 1
        exact congrFun ht 0
      have h2 : label 2 0 = observed 2 := by
        have ht : label 2 = fun _ => observed 2 := by simpa [leftThree] using hf 2
        exact congrFun ht 0
      refine ⟨label 1 0, ?_⟩
      simp [Fin.sum_univ_three, ← h0, ← h1, ← h2]
      simp [leftThree] at hc
      have h := triangle (label 1 0) (label 0 0) (label 2 0)
      rw [symm (label 1 0) (label 0 0)] at h
      omega
    · subst history
      have h0 : label 1 0 = observed 0 := by
        have ht : label 1 = fun _ => observed 0 := by simpa [rightThree] using hf 0
        exact congrFun ht 0
      have h1 : label 3 0 = observed 1 := by
        have ht : label 3 = fun _ => observed 1 := by simpa [rightThree] using hf 1
        exact congrFun ht 0
      have h2 : label 4 0 = observed 2 := by
        have ht : label 4 = fun _ => observed 2 := by simpa [rightThree] using hf 2
        exact congrFun ht 0
      refine ⟨label 2 0, ?_⟩
      simp [Fin.sum_univ_three, ← h0, ← h1, ← h2]
      simp [rightThree] at hc
      have h := triangle (label 2 0) (label 0 0) (label 1 0)
      rw [symm (label 2 0) (label 0 0)] at h
      omega
  · rintro ⟨center, hcost⟩
    let label (v : ℕ) : Word 1 alphabet := fun _ => match v with
      | 2 => observed 2
      | 3 => observed 0
      | 4 => observed 1
      | _ => center
    refine ⟨[firstEvent, firstEvent], leftThree, label, by decide, rfl, rfl, ?_, ?_⟩
    · intro i
      fin_cases i <;> rfl
    · simp [leftThree, label, zero]
      simp [Fin.sum_univ_three] at hcost
      omega
