module
public import BeamDependence.Optima

public section

namespace BeamDependence

theorem exactLetter_none_of_length {A : PairAlignment} {i : ℕ} (h : A.length ≤ i) :
    exactLetter A i = none := by
  rw [exactLetter, List.getElem?_eq_none h]

theorem maximalRun_unique {A : PairAlignment} {winner rival : BeamSource}
    (hw : maximalRun A winner) (hr : maximalRun A rival)
    (hs : ∀ i : Fin A.length, exactLetter A i ≠ none →
      winner.column ≤ i.val ∧ i.val < winner.column + winner.word.length) :
    rival = winner := by
  obtain ⟨hwn, hwmatch, _, hwend⟩ := hw
  obtain ⟨hrn, hrmatch, hrstart, hrend⟩ := hr
  have hwp : 0 < winner.word.length := List.length_pos_iff.mpr hwn
  have hrp : 0 < rival.word.length := List.length_pos_iff.mpr hrn
  have hmatch (b : BeamSource)
      (h : ∀ i, i < b.word.length → exactLetter A (b.column + i) = b.word[i]?)
      (j : ℕ) (hj : j < b.word.length) :
      exactLetter A (b.column + j) ≠ none := by
    rw [h j hj, List.getElem?_eq_getElem hj]
    simp
  have hfirst := hmatch rival hrmatch 0 hrp
  simp only [Nat.add_zero] at hfirst
  have hfirst_lt : rival.column < A.length := by
    by_contra! h
    exact hfirst (exactLetter_none_of_length h)
  obtain ⟨hstart_le, hstart_lt⟩ := hs ⟨rival.column, hfirst_lt⟩ hfirst
  change winner.column ≤ rival.column at hstart_le
  change rival.column < winner.column + winner.word.length at hstart_lt
  have hstart : rival.column = winner.column := by
    by_contra hn
    have hn0 : rival.column ≠ 0 := by omega
    have hp : winner.column + (rival.column - 1 - winner.column) = rival.column - 1 := by omega
    have hp' : rival.column - 1 - winner.column < winner.word.length := by omega
    apply hmatch winner hwmatch _ hp'
    rw [hp]
    exact hrstart.resolve_left hn0
  have hlen : rival.word.length = winner.word.length := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · apply hmatch winner hwmatch _ h
      simpa [hstart] using hrend
    · apply hmatch rival hrmatch _ h
      simpa [hstart] using hwend
  have hword : rival.word = winner.word := by
    apply List.ext_getElem?
    intro i
    by_cases h : i < rival.word.length
    · rw [← hrmatch i h, ← hwmatch i (by omega), hstart]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  cases winner
  cases rival
  congr

set_option maxRecDepth 4000 in
set_option maxHeartbeats 700000 in
theorem source_pair_optima (idx : Fin 4) :
    let (i, j, expected, score, word, column) := sourceCases idx
    pairScore sourceScoring expected = score ∧
    (∀ A, optimalPair sourceScoring (baseRows i) (baseRows j) A ↔ A = expected) ∧
    (∀ b, maximalRun expected b ↔ b = ⟨word, column⟩) := by
  have pairs (i : Fin 4) :
      let (x, y, expected, _, _, _) := sourceCases i
      (bestRow sourceScoring (baseRows x) (baseRows y)).best.alignments = [expected] := by
    fin_cases i <;> decide
  have scores (i : Fin 4) :
      let (_, _, expected, score, _, _) := sourceCases i
      pairScore sourceScoring expected = score := by
    fin_cases i <;> decide
  have words (i : Fin 4) :
      let (_, _, expected, _, word, column) := sourceCases i
      maximalRun expected ⟨word, column⟩ := by
    fin_cases i <;> refine ⟨by decide, ?_, by decide, by decide⟩
    all_goals
      intro j hj
      first | change j < 2 at hj | change j < 4 at hj
      interval_cases j <;> decide
  have sparse (i : Fin 4) :
      let (_, _, expected, _, word, column) := sourceCases i
      ∀ j : Fin expected.length, exactLetter expected (j : ℕ) ≠ none →
        column ≤ j.val ∧ j.val < column + word.length := by
    fin_cases i <;> intro j <;> fin_cases j <;> decide
  have hp := pairs idx
  have hs := scores idx
  have hw := words idx
  have hd := sparse idx
  generalize sourceCases idx = spec at hp hs hw hd ⊢
  obtain ⟨i, j, expected, score, word, column⟩ := spec
  refine ⟨hs, ?_, ?_⟩
  · intro A
    change (bestRow sourceScoring (baseRows i) (baseRows j)).best.alignments = [expected] at hp
    rw [bestPair_iff, hp, List.mem_singleton]
  · intro b
    exact ⟨fun h => maximalRun_unique hw h hd, fun h => h ▸ hw⟩

theorem column_lt_of_residue_lt {k : ℕ} {A : Alignment k} {row : Fin k}
    {r s c d : ℕ} (hc : containsAt A row r c) (hd : containsAt A row s d)
    (h : r < s) : c < d := by
  by_contra! hcd
  have htake : (A.take d).Sublist (A.take c) := by
    have hsub := List.take_sublist d (A.take c)
    simpa [List.take_take, min_eq_left hcd] using hsub
  have hlen := (htake.filterMap (fun col => col row)).length_le
  rw [hd.1, hc.1] at hlen
  omega

theorem kept_beams_order {k : ℕ} {A : Alignment k} {a b : Anchor k}
    (ha : a.word ≠ []) (hb : b.word ≠ []) (hd : disjointInRows a b)
    (hka : keeps A a) (hkb : keeps A b) :
    beforeEachRow a b ∨ beforeEachRow b a := by
  obtain ⟨c, hc⟩ := hka
  obtain ⟨d, hdc⟩ := hkb
  have hpa (i : Fin k) : containsAt A i (a.start i) c := by
    simpa using hc i 0 (List.length_pos_iff.mpr ha)
  have hpb (i : Fin k) : containsAt A i (b.start i) d := by
    simpa using hdc i 0 (List.length_pos_iff.mpr hb)
  by_cases h : c < d
  · refine Or.inl fun i => (hd i).resolve_right fun hi => ?_
    have hba : b.start i < a.start i := by have := List.length_pos_iff.mpr hb; omega
    exact (not_lt_of_ge h.le) (column_lt_of_residue_lt (hpb i) (hpa i) hba)
  · refine Or.inr fun i => (hd i).resolve_left fun hi => ?_
    have hab : a.start i < b.start i := by have := List.length_pos_iff.mpr ha; omega
    exact h (column_lt_of_residue_lt (hpa i) (hpb i) hab)

theorem incompatible_completions (n : ℕ) {A B : Alignment 4}
    (ha : keeps A (kqBeam n)) (hb : keeps B (lwBeam n)) : A ≠ B := by
  rintro rfl
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  have hkc (i : Fin 4) : containsAt A i ((kqBeam n).start i) c := by
    simpa using hc i 0 (by change 0 < 2; decide)
  have hlc (i : Fin 4) : containsAt A i ((lwBeam n).start i) d := by
    simpa using hd i 0 (by change 0 < 2; decide)
  have h₁ : (kqBeam n).start 0 < (lwBeam n).start 0 := by change n + 2 < n + 4; omega
  have h₂ : (lwBeam n).start 1 < (kqBeam n).start 1 := by change n + 0 < n + 2; omega
  exact (column_lt_of_residue_lt (hkc 0) (hlc 0) h₁).not_gt
    (column_lt_of_residue_lt (hlc 1) (hkc 1) h₂)

theorem fixture_harvested (cases : List (Fin 4)) (source : BeamSource) :
    harvested baseRows sourceScoring (cases.map casePair) source ↔
      ∃ idx ∈ cases, source = caseSource idx := by
  have one (idx : Fin 4) :
      (∃ A, optimalPair sourceScoring (baseRows (casePair idx).1) (baseRows (casePair idx).2) A ∧
        maximalRun A source) ↔ source = caseSource idx := by
    have h := source_pair_optima idx
    unfold casePair caseSource
    generalize sourceCases idx = spec at h ⊢
    obtain ⟨i, j, expected, score, word, column⟩ := spec
    obtain ⟨_, optimum, run⟩ := h
    constructor
    · rintro ⟨A, hA, hrun⟩
      rwa [(optimum A).mp hA, run] at hrun
    · intro hsource
      exact ⟨expected, (optimum _).mpr rfl, (run source).mpr hsource⟩
  constructor
  · rintro ⟨e, he, A, hA⟩
    obtain ⟨idx, hm, rfl⟩ := List.mem_map.mp he
    exact ⟨idx, hm, (one idx).mp ⟨A, hA⟩⟩
  · rintro ⟨idx, hi, he⟩
    obtain ⟨A, ha⟩ := (one idx).mpr he
    exact ⟨casePair idx, List.mem_map.mpr ⟨idx, hi, rfl⟩, A, ha⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 500000 in
theorem fixture_channels (idx : Fin 4) (a : Anchor 4) :
    channel baseRows 5 (caseSource idx) a ↔
      (idx = 0 ∧ a = kqBeam 0) ∨ (idx = 1 ∧ a = lwBeam 0) := by
  have table (i row : Fin 4) (start : Fin 14) :
      (i = 0 ∨ i = 1) →
      ((baseRows row).drop start.val).take (caseSource i).word.length = (caseSource i).word →
        (i = 0 ∧ start.val = (kqBeam 0).start row) ∨
        (i = 1 ∧ start.val = (lwBeam 0).start row) := by
    fin_cases i <;> fin_cases row <;> fin_cases start <;> decide
  have active (i : Fin 4) (start : Fin 14) :
      ((baseRows 0).drop start.val).take (caseSource i).word.length = (caseSource i).word →
        i = 0 ∨ i = 1 := by
    fin_cases i <;> fin_cases start <;> decide
  have maxCenter (i : Fin 4) : (caseSource i).column ≤ 8 := by fin_cases i <;> decide
  constructor
  · intro ha
    obtain ⟨⟨_, hmatch⟩, hword, shift⟩ := ha
    have bounded (row : Fin 4) : a.start row < 14 := by
      have hs := (shift row).1
      have hm := maxCenter idx
      omega
    have occurs (row : Fin 4) :
        ((baseRows row).drop (a.start row)).take (caseSource idx).word.length =
          (caseSource idx).word := by simpa [hword] using hmatch row
    have hi := active idx ⟨a.start 0, bounded 0⟩ (occurs 0)
    have info (row : Fin 4) :
        (idx = 0 ∧ a.start row = (kqBeam 0).start row) ∨
        (idx = 1 ∧ a.start row = (lwBeam 0).start row) := by
      exact table idx row ⟨a.start row, bounded row⟩ hi (occurs row)
    have eqAnchor (target : Anchor 4) (hw : a.word = target.word)
        (hs : ∀ row, a.start row = target.start row) : a = target := by
      cases a
      cases target
      exact congr (congrArg Anchor.mk hw) (funext hs)
    rcases info 0 with h | h
    · refine Or.inl ⟨h.1, eqAnchor (kqBeam 0) (by rw [h.1] at hword; exact hword) fun row => ?_⟩
      exact ((info row).resolve_right (fun v => by rw [h.1] at v; exact (by decide : (0 : Fin 4) ≠ 1) v.1)).2
    · refine Or.inr ⟨h.1, eqAnchor (lwBeam 0) (by rw [h.1] at hword; exact hword) fun row => ?_⟩
      exact ((info row).resolve_left (fun v => by rw [h.1] at v; exact (by decide : (1 : Fin 4) ≠ 0) v.1)).2
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals
      refine ⟨⟨by decide, ?_⟩, rfl, ?_⟩
      · intro i; fin_cases i <;> decide
      · intro i; fin_cases i <;> decide

theorem strongest_unpadded (second all : Bool) (a : Anchor 4) :
    strongest baseRows sourceScoring
      (if second then (if all then secondPairs else secondPairs.take 1)
       else (if all then firstPairs else firstPairs.take 1)) 5 a ↔
    a = if second then lwBeam 0 else kqBeam 0 := by
  have hp :
      (scheduleCases second all).map casePair =
      (if second then (if all then secondPairs else secondPairs.take 1)
       else (if all then firstPairs else firstPairs.take 1)) := by
    cases second <;> cases all <;> rfl
  rw [← hp]
  have candidate (b : Anchor 4) : (∃ s,
      harvested baseRows sourceScoring ((scheduleCases second all).map casePair) s ∧
        channel baseRows 5 s b) ↔ b = if second then lwBeam 0 else kqBeam 0 := by
    simp only [fixture_harvested]
    constructor
    · rintro ⟨s, ⟨i, hi, rfl⟩, hc⟩
      rw [fixture_channels] at hc
      cases second <;> cases all <;>
        fin_cases i <;> simp_all [scheduleCases, List.mem_cons]
    · intro hb
      refine ⟨caseSource (if second then 1 else 0), ⟨_, ?_, rfl⟩, ?_⟩
      · cases second <;> cases all <;> simp [scheduleCases]
      · rw [fixture_channels]
        cases second <;> simpa using hb
  constructor
  · intro h; exact (candidate a).mp h.1
  · intro h
    refine ⟨(candidate a).mpr h, fun other s hs hc => ?_⟩
    rw [h, (candidate other).mp ⟨s, hs, hc⟩]

end BeamDependence
