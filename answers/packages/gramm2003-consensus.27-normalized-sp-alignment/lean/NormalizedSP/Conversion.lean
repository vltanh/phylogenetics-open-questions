import NormalizedSP.Lattice

namespace NormalizedSP

/-- Ordinary padded alignment columns; erasing `none` in each row spells the input. -/
def spellColumns {A : Type*} {q : ℕ} : List (Fin q → Option A) → Fin q → List A
  | [], _ => []
  | c :: cs, i => (c i).toList ++ spellColumns cs i

def columnWeight {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (c : Fin q → Option A) : ℕ :=
  weightedCost discrete (List.ofFn fun i => (weights i, c i))

def columnsWeight {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) : List (Fin q → Option A) → ℕ
  | [] => 0
  | c :: cs => columnWeight weights c + columnsWeight weights cs

def columnMask {A : Type*} {q : ℕ} (c : Fin q → Option A) : Fin q → Bool :=
  fun i => (c i).isSome

def prefixState {A : Type*} {q : ℕ} (p : Fin q → ℕ)
    (cs : List (Fin q → Option A)) : Fin q → ℕ :=
  fun i => p i + (spellColumns cs i).length

def NonemptyColumns {A : Type*} {q : ℕ} (cs : List (Fin q → Option A)) : Prop :=
  ∀ c ∈ cs, ∃ i, c i ≠ none

def IsColumnAlignment {A : Type*} {q : ℕ}
    (words : Fin q → List A) (cs : List (Fin q → Option A)) : Prop :=
  NonemptyColumns cs ∧ ∀ i, spellColumns cs i = words i

def SourceSuffix {A : Type*} {q : ℕ} (words : Fin q → List A)
    (p : Fin q → ℕ) (cs : List (Fin q → Option A)) : Prop :=
  ∀ i, p i ≤ (words i).length ∧ (words i).drop (p i) = spellColumns cs i

def AllowedPrefixes {A : Type*} {q : ℕ} (allowed : (Fin q → ℕ) → Prop)
    (p : Fin q → ℕ) (cs : List (Fin q → Option A)) : Prop :=
  ∀ pre post, cs = pre ++ post → allowed (prefixState p pre)

theorem spellColumns_append {A : Type*} {q : ℕ}
    (xs ys : List (Fin q → Option A)) (i : Fin q) :
    spellColumns (xs ++ ys) i = spellColumns xs i ++ spellColumns ys i := by
  induction xs with
  | nil => rfl
  | cons c xs ih => simp [spellColumns, ih, List.append_assoc]

theorem columnsWeight_append {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (xs ys : List (Fin q → Option A)) :
    columnsWeight weights (xs ++ ys) = columnsWeight weights xs + columnsWeight weights ys := by
  induction xs with
  | nil => simp [columnsWeight]
  | cons c xs ih => simp [columnsWeight, ih, Nat.add_assoc]

theorem prefixState_cons {A : Type*} {q : ℕ} (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A)) :
    prefixState p (c :: cs) = prefixState (nextState p (columnMask c)) cs := by
  funext i
  cases h : c i <;> simp [prefixState, spellColumns, nextState, columnMask, h,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem prefixState_nil {A : Type*} {q : ℕ} (p : Fin q → ℕ) :
    prefixState p ([] : List (Fin q → Option A)) = p := by
  funext i
  rfl

theorem drop_head_getElem {A : Type*} (xs : List A) (n : ℕ) :
    (xs.drop n).head? = xs[n]? := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons a xs ih =>
      cases n with
      | zero => rfl
      | succ n => simpa using ih n

theorem drop_succ_tail {A : Type*} (xs : List A) (n : ℕ) :
    xs.drop (n + 1) = (xs.drop n).tail := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons a xs ih =>
      cases n with
      | zero => rfl
      | succ n => simpa using ih n

theorem getElem_some_of_lt {A : Type*} (xs : List A) (n : ℕ)
    (h : n < xs.length) : ∃ a, xs[n]? = some a := by
  induction xs generalizing n with
  | nil => simp at h
  | cons a xs ih =>
      cases n with
      | zero => exact ⟨a, rfl⟩
      | succ n =>
          obtain ⟨b, hb⟩ := ih n (by simpa using h)
          exact ⟨b, by simpa using hb⟩

theorem drop_cons_of_getElem {A : Type*} (xs : List A) (n : ℕ) (a : A)
    (h : xs[n]? = some a) : xs.drop n = a :: xs.drop (n + 1) := by
  have hh : (xs.drop n).head? = some a := by rw [drop_head_getElem, h]
  have ht := drop_succ_tail xs n
  cases hd : xs.drop n with
  | nil => simp [hd] at hh
  | cons b bs =>
      have hba : b = a := by simpa [hd] using hh
      subst b
      have hn : xs.drop (n + 1) = bs := by simpa [hd] using ht
      simp [hd, hn]

theorem legal_column_mask {A : Type*} {q : ℕ}
    (words : Fin q → List A) (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A))
    (hs : SourceSuffix words p (c :: cs)) (hc : ∃ i, c i ≠ none) :
    legalMask words p (columnMask c) := by
  constructor
  · obtain ⟨i, hi⟩ := hc
    refine ⟨i, ?_⟩
    cases he : c i <;> simp [columnMask, he] at *
  · intro i hi
    have hl := congrArg List.length (hs i).2
    cases he : c i with
    | none => simp [columnMask, he] at hi
    | some a =>
        simp only [spellColumns, he, Option.toList_some, List.cons_append,
          List.nil_append, List.length_cons, List.length_drop] at hl
        omega

theorem mask_column_eq {A : Type*} {q : ℕ}
    (words : Fin q → List A) (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A))
    (hs : SourceSuffix words p (c :: cs)) :
    maskColumn words p (columnMask c) = c := by
  funext i
  cases he : c i with
  | none => simp [maskColumn, columnMask, he]
  | some a =>
      have hh : (words i)[p i]? = some a := by
        rw [← drop_head_getElem, (hs i).2]
        simp [spellColumns, he]
      simp [maskColumn, columnMask, he, hh]

theorem suffix_after_column {A : Type*} {q : ℕ}
    (words : Fin q → List A) (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A))
    (hs : SourceSuffix words p (c :: cs)) :
    SourceSuffix words (nextState p (columnMask c)) cs := by
  intro i
  have hi := hs i
  cases he : c i with
  | none => simpa [nextState, columnMask, spellColumns, he] using hi
  | some a =>
      have hl := congrArg List.length hi.2
      have hb : p i + 1 ≤ (words i).length := by
        simp [spellColumns, he, List.length_drop] at hl
        omega
      refine ⟨by simpa [nextState, columnMask, he] using hb, ?_⟩
      simp only [nextState, columnMask, he, Option.isSome_some, ↓reduceIte]
      rw [drop_succ_tail, hi.2]
      simp [spellColumns, he]

theorem allowed_prefixes_tail {A : Type*} {q : ℕ}
    (allowed : (Fin q → ℕ) → Prop) (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A))
    (h : AllowedPrefixes allowed p (c :: cs)) :
    AllowedPrefixes allowed (nextState p (columnMask c)) cs := by
  intro pre post he
  have hh := h (c :: pre) post (by simp [he])
  simpa only [prefixState_cons] using hh

theorem allowed_prefixes_cons {A : Type*} {q : ℕ}
    (allowed : (Fin q → ℕ) → Prop) (p : Fin q → ℕ)
    (c : Fin q → Option A) (cs : List (Fin q → Option A))
    (hp : allowed p)
    (ht : AllowedPrefixes allowed (nextState p (columnMask c)) cs) :
    AllowedPrefixes allowed p (c :: cs) := by
  intro pre post he
  cases pre with
  | nil => simpa [prefixState_nil] using hp
  | cons d pre =>
      obtain ⟨hcd, hrest⟩ : c = d ∧ cs = pre ++ post := List.cons.inj he
      subst d
      rw [prefixState_cons]
      exact ht pre post hrest

/-- Every literal padded alignment determines a path of exactly its column cost. -/
theorem columns_to_path {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) (cs : List (Fin q → Option A))
    (p : Fin q → ℕ) (hs : SourceSuffix words p cs)
    (hn : NonemptyColumns cs) (ha : AllowedPrefixes allowed p cs) :
    Path (latticeProblem weights words allowed) p (columnsWeight weights cs) cs.length := by
  induction cs generalizing p with
  | nil =>
      apply Path.stop
      apply (lattice_terminal_iff weights words allowed p).mpr
      intro i
      have hb := (hs i).1
      have hl := congrArg List.length (hs i).2
      simp [spellColumns, List.length_drop] at hl
      omega
  | cons c cs ih =>
      have hl := legal_column_mask words p c cs hs (hn c (by simp))
      have he := mask_column_eq words p c cs hs
      have hnext := suffix_after_column words p c cs hs
      have hat := allowed_prefixes_tail allowed p c cs ha
      have hallow : allowed (nextState p (columnMask c)) := by
        have hh := hat [] cs rfl
        simpa [prefixState_nil] using hh
      have htail := ih (nextState p (columnMask c)) hnext
        (fun d hd => hn d (by simp [hd])) hat
      have hnot : (latticeProblem weights words allowed).terminal p = false := by
        cases ht : (latticeProblem weights words allowed).terminal p with
        | false => rfl
        | true =>
            have ht' := (lattice_terminal_iff weights words allowed p).mp ht
            obtain ⟨i, hi⟩ := hl.1
            have hlt := hl.2 i hi
            have := ht' i
            omega
      have hcost : maskCost weights words p (columnMask c) = columnWeight weights c := by
        simp only [maskCost, columnWeight, he]
      have hmove : (columnWeight weights c, nextState p (columnMask c)) ∈
          (latticeProblem weights words allowed).moves p := by
        apply (lattice_move_iff weights words allowed p _ _).mpr
        exact ⟨columnMask c, hl, hallow, hcost, rfl⟩
      simpa only [columnsWeight, List.length_cons] using Path.step hnot hmove htail

theorem legal_mask_roundtrip {A : Type*} {q : ℕ}
    (words : Fin q → List A) (p : Fin q → ℕ) (mask : Fin q → Bool)
    (h : legalMask words p mask) : columnMask (maskColumn words p mask) = mask := by
  funext i
  cases hm : mask i with
  | false => simp [columnMask, maskColumn, hm]
  | true =>
      obtain ⟨a, ha⟩ := getElem_some_of_lt (words i) (p i) (h.2 i hm)
      simp [columnMask, maskColumn, hm, ha]

theorem suffix_before_mask {A : Type*} {q : ℕ}
    (words : Fin q → List A) (p : Fin q → ℕ) (mask : Fin q → Bool)
    (cs : List (Fin q → Option A)) (hl : legalMask words p mask)
    (hs : SourceSuffix words (nextState p mask) cs) :
    SourceSuffix words p (maskColumn words p mask :: cs) := by
  intro i
  have hi := hs i
  cases hm : mask i with
  | false => simpa [spellColumns, nextState, maskColumn, hm] using hi
  | true =>
      have hlt := hl.2 i hm
      obtain ⟨a, ha⟩ := getElem_some_of_lt (words i) (p i) hlt
      refine ⟨by omega, ?_⟩
      have ht : (words i).drop (p i + 1) = spellColumns cs i := by
        simpa [nextState, hm] using hi.2
      rw [drop_cons_of_getElem (words i) (p i) a ha, ht]
      simp [spellColumns, maskColumn, hm, ha]

/-- Conversely every lattice path expands to ordinary padded input rows. -/
theorem path_to_columns {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A)
    (allowed : (Fin q → ℕ) → Prop) {p : Fin q → ℕ} {cost len : ℕ}
    (hp : Path (latticeProblem weights words allowed) p cost len)
    (ha : allowed p) :
    ∃ cs : List (Fin q → Option A),
      SourceSuffix words p cs ∧ NonemptyColumns cs ∧
      AllowedPrefixes allowed p cs ∧ columnsWeight weights cs = cost ∧ cs.length = len := by
  revert ha
  induction hp with
  | @stop s ht =>
      intro ha
      have hs := (lattice_terminal_iff weights words allowed s).mp ht
      refine ⟨[], ?_, ?_, ?_, rfl, rfl⟩
      · intro i
        simp [hs i, spellColumns]
      · simp [NonemptyColumns]
      · intro pre post he
        have hh : pre = [] := (List.append_eq_nil_iff.mp he.symm).1
        subst pre
        simpa [prefixState_nil] using ha
  | @step s t a c n hstop hm htail ih =>
      intro ha
      obtain ⟨mask, hl, hn, hcost, heq⟩ :=
        (lattice_move_iff weights words allowed s t a).mp hm
      subst t
      obtain ⟨cs, hs, hne, hal, hc, hlen⟩ := ih hn
      let col := maskColumn words s mask
      have hround : columnMask col = mask := legal_mask_roundtrip words s mask hl
      have hcolne : ∃ i, col i ≠ none := by
        obtain ⟨i, hi⟩ := hl.1
        obtain ⟨x, hx⟩ := getElem_some_of_lt (words i) (s i) (hl.2 i hi)
        exact ⟨i, by simp [col, maskColumn, hi, hx]⟩
      refine ⟨col :: cs, suffix_before_mask words s mask cs hl hs, ?_, ?_, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hcolne
        · exact hne d hd
      · apply allowed_prefixes_cons allowed s col cs ha
        simpa only [hround] using hal
      · simp only [columnsWeight, hc]
        have hcolcost : columnWeight weights col = a := by
          simpa only [columnWeight, maskCost, col] using hcost
        rw [hcolcost]
      · simp [hlen]

/-- Exact decision equivalence for actual column alignments in the band.
    Both conversions are proved above; no representation equivalence is a hypothesis. -/
theorem banded_alignment_decision {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (words : Fin q → List A) (B K : ℕ) :
    bellman (latticeProblem weights words (inBand B)) (K + 1)
        (∑ i, (words i).length) (fun _ => 0) ≤ K ↔
      ∃ cs : List (Fin q → Option A), IsColumnAlignment words cs ∧
        AllowedPrefixes (inBand B) (fun _ => 0) cs ∧ columnsWeight weights cs ≤ K := by
  rw [banded_decision]
  constructor
  · rintro ⟨c, n, hp, hc⟩
    obtain ⟨cs, hs, hn, ha, hcost, _⟩ := path_to_columns weights words (inBand B) hp
      (by simp [inBand])
    refine ⟨cs, ⟨hn, ?_⟩, ha, ?_⟩
    · intro i
      simpa using (hs i).2.symm
    · simpa only [hcost] using hc
  · rintro ⟨cs, ⟨hn, hw⟩, ha, hc⟩
    have hs : SourceSuffix words (fun _ => 0) cs := by
      intro i
      exact ⟨Nat.zero_le _, by simpa using (hw i).symm⟩
    exact ⟨columnsWeight weights cs, cs.length,
      columns_to_path weights words (inBand B) cs (fun _ => 0) hs hn ha, hc⟩

end NormalizedSP
