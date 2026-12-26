module

public import StrAlRefine.Defs

public section

open scoped BigOperators

set_option autoImplicit false

namespace StrAlRefine

private theorem lastRetained_append (front back : List Observation) :
    lastRetained (front ++ back) = (lastRetained back).or (lastRetained front) := by
  unfold lastRetained
  rw [List.filter_append, List.getLast?_append]
  cases (List.filter informative back).getLast? <;> rfl

private theorem retainedSeen (history : List Observation) :
    match lastRetained history with
    | none => seenLeft history = false ∧ seenRight history = false
    | some .both => seenLeft history = true ∧ seenRight history = true
    | some .left => seenLeft history = true
    | some .right => seenRight history = true := by
  induction history using List.reverseRecOn with
  | nil => simp [lastRetained, seenLeft, seenRight]
  | append_singleton front observation ih =>
    rcases observation with ⟨a, b⟩
    cases a <;> cases b <;>
      simp [lastRetained, informative, pairMove, seenLeft, seenRight] at *
    exact ih

private theorem known_of_drop (history : List Observation) (d : ℕ) {last : Move}
    (known : lastRetained (history.drop d) = some last) : lastRetained history = some last := by
  have h := lastRetained_append (history.take d) (history.drop d)
  rwa [List.take_append_drop, known] at h

private theorem openingSound (history : List Observation) (move : Move) (k : ℕ) :
    (openingBounds history move k).1 ≤ needsOpen history move ∧
      needsOpen history move ≤ (openingBounds history move k).2 := by
  cases vis : lastRetained (suffix history k) with
  | some known =>
    have actual := known_of_drop history (history.length - k) vis
    simp [openingBounds, vis, needsOpen, actual]
  | none =>
    have supported := retainedSeen history
    cases l : seenLeft history <;> cases r : seenRight history <;>
      cases actual : lastRetained history with
    | none => simp_all [openingBounds, needsOpen]
    | some last =>
      cases last <;> cases move <;> simp_all [openingBounds, needsOpen]

/-- Increasing suffix length only tightens the interval for a gap-opening indicator. -/
theorem monotoneOpening (history : List Observation) (move : Move) (k : ℕ) :
    (openingBounds history move k).1 ≤ (openingBounds history move (k+1)).1 ∧
    (openingBounds history move (k+1)).1 ≤ needsOpen history move ∧
    needsOpen history move ≤ (openingBounds history move (k+1)).2 ∧
    (openingBounds history move (k+1)).2 ≤ (openingBounds history move k).2 := by
  have sound := openingSound history move (k+1)
  have dropExtra : suffix history k = (suffix history (k+1)).drop
      ((history.length-k) - (history.length-(k+1))) := by
    simp only [suffix, List.drop_drop]
    congr 1
    omega
  have tight :
      (openingBounds history move k).1 ≤ (openingBounds history move (k+1)).1 ∧
        (openingBounds history move (k+1)).2 ≤ (openingBounds history move k).2 := by
    cases known : lastRetained (suffix history k) with
    | some prior =>
      have recent := known_of_drop (suffix history (k+1))
        ((history.length-k) - (history.length-(k+1))) (dropExtra ▸ known)
      simp [openingBounds, known, recent]
    | none =>
      cases recent : lastRetained (suffix history (k+1)) with
      | none => simp [openingBounds, known, recent]
      | some prior =>
        have actual := known_of_drop history (history.length-(k+1)) recent
        simpa [openingBounds, recent, needsOpen, actual] using openingSound history move k
  exact ⟨tight.1, sound.1, sound.2, tight.2⟩

private theorem leftCount_append (p q : List Move) :
    leftCount (p ++ q) = leftCount p + leftCount q := by simp [leftCount]

private theorem rightCount_append (p q : List Move) :
    rightCount (p ++ q) = rightCount p + rightCount q := by simp [rightCount]

private theorem observe_length (L R : List Bool) (p : List Move) :
    (observe L R p).length = p.length := by
  induction p generalizing L R with
  | nil => rfl
  | cons m p ih => cases m <;> simp [observe, ih]

private theorem observe_append (L R : List Bool) (p q : List Move) :
    observe L R (p ++ q) = observe L R p ++
      observe (L.drop (leftCount p)) (R.drop (rightCount p)) q := by
  induction p generalizing L R with
  | nil => simp [observe, leftCount, rightCount]
  | cons m p ih =>
    cases m <;> simp [observe, leftCount, rightCount, ih, Nat.add_comm]

private theorem observe_drop (L R : List Bool) (p : List Move) (d : ℕ) (hd : d ≤ p.length) :
    (observe L R p).drop d =
      observe (L.drop (leftCount (p.take d))) (R.drop (rightCount (p.take d))) (p.drop d) := by
  have h := observe_append L R (p.take d) (p.drop d)
  rw [List.take_append_drop] at h
  rw [h]
  simp [observe_length, Nat.min_eq_left hd]

private theorem seenLeft_observe (L R : List Bool) (p : List Move) :
    seenLeft (observe L R p) = (L.take (leftCount p)).any id := by
  induction p generalizing L R with
  | nil => simp [observe, seenLeft, leftCount]
  | cons m p ih =>
    simp only [seenLeft] at ih
    cases m <;> cases L <;> simp [observe, output, seenLeft, leftCount, ih]

private theorem seenRight_observe (L R : List Bool) (p : List Move) :
    seenRight (observe L R p) = (R.take (rightCount p)).any id := by
  induction p generalizing L R with
  | nil => simp [observe, seenRight, rightCount]
  | cons m p ih =>
    simp only [seenRight] at ih
    cases m <;> cases R <;> simp [observe, output, seenRight, rightCount, ih]

private theorem suffixObserve (L R : List Bool) (p : List Move) (k : ℕ) :
    suffix (observe L R p) k = observe (L.drop (leftCount (p.take (p.length-k))))
      (R.drop (rightCount (p.take (p.length-k)))) (suffix p k) := by
  simp only [suffix, observe_length]
  exact observe_drop L R p _ (by omega)

private theorem leftCount_prefix (p : List Move) (k : ℕ) :
    leftCount (p.take (p.length-k)) + leftCount (suffix p k) = leftCount p := by
  rw [← leftCount_append, suffix, List.take_append_drop]

private theorem rightCount_prefix (p : List Move) (k : ℕ) :
    rightCount (p.take (p.length-k)) + rightCount (suffix p k) = rightCount p := by
  rw [← rightCount_append, suffix, List.take_append_drop]

/-- Prefix coordinates and the suffix moves suffice for the finite-history cost bounds. -/
theorem commonSuffixState (L R : List Bool) (p q : List Move) (k : ℕ)
    (hl : leftCount p = leftCount q) (hr : rightCount p = rightCount q)
    (_hleft : leftCount p ≤ L.length) (_hright : rightCount p ≤ R.length)
    (same : suffix p k = suffix q k) (move : Move) :
    openingBounds (observe L R p) move k = openingBounds (observe L R q) move k := by
  have lp := leftCount_prefix p k
  have lq := leftCount_prefix q k
  have rp := rightCount_prefix p k
  have rq := rightCount_prefix q k
  rw [same] at lp rp
  have leftPrefix : leftCount (p.take (p.length-k)) = leftCount (q.take (q.length-k)) := by omega
  have rightPrefix : rightCount (p.take (p.length-k)) = rightCount (q.take (q.length-k)) := by omega
  have sameObservation : suffix (observe L R p) k = suffix (observe L R q) k := by
    rw [suffixObserve, suffixObserve, leftPrefix, rightPrefix, same]
  simp only [openingBounds, sameObservation, seenLeft_observe, seenRight_observe, hl, hr]

private theorem length_le_counts (p : List Move) : p.length ≤ leftCount p + rightCount p := by
  induction p with
  | nil => simp [leftCount, rightCount]
  | cons m rest ih =>
    cases m <;> simp [leftCount, rightCount] at ih ⊢ <;> omega

private theorem trailing_of_drop (L : List Bool) (d : ℕ)
    (blank : (L.drop d).any id = false) : (L.drop d).length ≤ trailingGap L := by
  have allBlank : ∀ b ∈ (L.drop d).reverse, (!b) = true := by
    intro b hb
    cases b with
    | false => rfl
    | true =>
      have hit : (L.drop d).any id = true := List.any_eq_true.mpr ⟨true, by simpa using hb, rfl⟩
      simp [blank] at hit
  have split : L.reverse = (L.drop d).reverse ++ (L.take d).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  unfold trailingGap
  rw [split, List.takeWhile_append_of_pos allBlank, List.length_append, List.length_reverse]
  omega

private theorem exact_when_no_unknown (history : List Observation) (move : Move) (k : ℕ)
    (known : lastRetained (suffix history k) ≠ none ∨
      ¬ (seenLeft history = true ∧ seenRight history = true)) :
    openingBounds history move k = (needsOpen history move, needsOpen history move) := by
  cases vis : lastRetained (suffix history k) with
  | some last =>
    have actual := known_of_drop history (history.length-k) vis
    simp [openingBounds, vis, needsOpen, actual]
  | none =>
    have h := known.resolve_left (by simp [vis])
    have same : (openingBounds history move k).1 = (openingBounds history move k).2 := by
      cases l : seenLeft history <;> cases r : seenRight history <;>
        simp_all [openingBounds]
    have bound := openingSound history move k
    have exactVal := le_antisymm bound.1 (same.symm ▸ bound.2)
    exact Prod.ext exactVal (same.symm.trans exactVal)

/-- One more move than the total trailing gap length always resolves a relevant pair. -/
theorem sufficientDepth (L R : List Bool) (path : List Move)
    (hp : complete L R path) (move : Move) (k : ℕ)
    (hk : trailingGap L + trailingGap R < k) :
    openingBounds (observe L R path) move k =
      (needsOpen (observe L R path) move, needsOpen (observe L R path) move) := by
  apply exact_when_no_unknown
  by_cases vis : lastRetained (suffix (observe L R path) k) = none
  · right
    rintro ⟨seenL, seenR⟩
    have hlen : k ≤ path.length := by
      by_contra! h
      have eq : suffix (observe L R path) k = observe L R path := by
        simp [suffix, observe_length, Nat.sub_eq_zero_of_le h.le]
      rw [eq] at vis
      have under := retainedSeen (observe L R path)
      simp [vis, seenL] at under
    let P := path.take (path.length-k)
    let S := suffix path k
    have lh : leftCount S = (L.drop (leftCount P)).length := by
      have parts := leftCount_prefix path k
      rw [List.length_drop, ← hp.1]
      dsimp [P, S] at *
      omega
    have rh : rightCount S = (R.drop (rightCount P)).length := by
      have parts := rightCount_prefix path k
      rw [List.length_drop, ← hp.2]
      dsimp [P, S] at *
      omega
    have bothBlank := retainedSeen (suffix (observe L R path) k)
    rw [vis] at bothBlank
    change seenLeft _ = false ∧ seenRight _ = false at bothBlank
    rw [suffixObserve] at bothBlank
    change seenLeft (observe (L.drop (leftCount P)) (R.drop (rightCount P)) S) = false ∧
      seenRight (observe (L.drop (leftCount P)) (R.drop (rightCount P)) S) = false at bothBlank
    simp only [seenLeft_observe, seenRight_observe, lh, rh, List.take_length] at bothBlank
    have lbound := trailing_of_drop L (leftCount P) bothBlank.1
    have rbound := trailing_of_drop R (rightCount P) bothBlank.2
    have moves := length_le_counts S
    have slen : S.length = k := by simp [S, suffix]; omega
    omega
  · exact Or.inl vis

private theorem trailing_split (L : List Bool) (h : true ∈ L) :
    ∃ front, L = front ++ true :: List.replicate (trailingGap L) false := by
  induction L using List.reverseRecOn with
  | nil => simp at h
  | append_singleton front last ih =>
    cases last with
    | true => exact ⟨front, by simp [trailingGap]⟩
    | false =>
      obtain ⟨frontPath, hprefix⟩ := ih (by simpa using h)
      have ht : trailingGap (front ++ [false]) = trailingGap front + 1 := by
        simp [trailingGap]
      refine ⟨frontPath, ?_⟩
      rw [ht, List.replicate_add]
      simpa [List.append_assoc] using congrArg (fun xs => xs ++ [false]) hprefix

private theorem suffix_of_append {α : Type} (p q : List α) (k : ℕ) (h : k ≤ q.length) :
    suffix (p ++ q) k = suffix q k := by
  simp only [suffix, List.length_append]
  rw [show p.length + q.length - k = p.length + (q.length-k) by omega]
  rw [← List.drop_drop, List.drop_append_length]

private theorem no_retained_when_unseen (history : List Observation)
    (hL : seenLeft history = false) (hR : seenRight history = false) :
    lastRetained history = none := by
  have h := retainedSeen history
  generalize lastRetained history = last at h ⊢
  cases last with
  | none => rfl
  | some m => cases m <;> simp [hL, hR] at h

/-- When both rows have been seen, this history depth is sharp over prefixes. -/
theorem necessaryHistory (L R : List Bool) (hl : true ∈ L) (hr : true ∈ R)
    (k : ℕ) (hk : k ≤ trailingGap L + trailingGap R)
    (move : Move) (hmove : move ≠ .both) :
    ∃ p q : List Move, complete L R p ∧ complete L R q ∧ suffix p k = suffix q k ∧
      needsOpen (observe L R p) move ≠ needsOpen (observe L R q) move := by
  let gL := trailingGap L
  let gR := trailingGap R
  obtain ⟨preL, leftSplit⟩ := trailing_split L hl
  obtain ⟨preR, rightSplit⟩ := trailing_split R hr
  change L = preL ++ true :: List.replicate gL false at leftSplit
  change R = preR ++ true :: List.replicate gR false at rightSplit
  let frontPath := List.replicate preL.length Move.left ++ List.replicate preR.length Move.right
  let tail := List.replicate gL Move.left ++ List.replicate gR Move.right
  let p := (frontPath ++ [Move.right, Move.left]) ++ tail
  let q := (frontPath ++ [Move.left, Move.right]) ++ tail
  have dropL : L.drop (leftCount frontPath) = true :: List.replicate gL false := by
    rw [show leftCount frontPath = preL.length by simp [frontPath, leftCount], leftSplit,
      List.drop_append_length]
  have dropR : R.drop (rightCount frontPath) = true :: List.replicate gR false := by
    rw [show rightCount frontPath = preR.length by simp [frontPath, rightCount], rightSplit,
      List.drop_append_length]
  have noTail : lastRetained (observe (List.replicate gL false) (List.replicate gR false) tail) =
      none := by
    apply no_retained_when_unseen
    · simp [seenLeft_observe]
    · simp [seenRight_observe]
  have pLast : lastRetained (observe L R p) = some .left := by
    unfold p
    rw [List.append_assoc, observe_append, lastRetained_append, dropL, dropR]
    change (lastRetained ([(false, true), (true, false)] ++
      observe (List.replicate gL false) (List.replicate gR false) tail)).or _ = _
    rw [lastRetained_append, noTail]
    rfl
  have qLast : lastRetained (observe L R q) = some .right := by
    unfold q
    rw [List.append_assoc, observe_append, lastRetained_append, dropL, dropR]
    change (lastRetained ([(true, false), (false, true)] ++
      observe (List.replicate gL false) (List.replicate gR false) tail)).or _ = _
    rw [lastRetained_append, noTail]
    rfl
  have lLen : L.length = preL.length + 1 + gL := by rw [leftSplit]; simp; omega
  have rLen : R.length = preR.length + 1 + gR := by rw [rightSplit]; simp; omega
  have pComplete : complete L R p := by
    simp [complete, p, frontPath, tail, leftCount, rightCount, lLen, rLen, Nat.add_assoc, Nat.add_comm]
  have qComplete : complete L R q := by
    simp [complete, q, frontPath, tail, leftCount, rightCount, lLen, rLen, Nat.add_assoc, Nat.add_comm]
  have sufficientTail : k ≤ tail.length := by simpa [tail, gL, gR] using hk
  have same : suffix p k = suffix q k := by
    unfold p q
    rw [suffix_of_append _ _ _ sufficientTail, suffix_of_append _ _ _ sufficientTail]
  refine ⟨p, q, pComplete, qComplete, same, ?_⟩
  cases move <;> simp_all [needsOpen]

/-- Per-path bounds follow by charging no unknown or every unknown opening. -/
theorem scoreSandwich {n : ℕ} (base : ℝ) (e : Fin n → Event) (k : ℕ)
    (hnonneg : ∀ i, 0 ≤ (e i).weight) :
    lowScore base e k ≤ lowScore base e (k+1) ∧
    lowScore base e (k+1) ≤ trueScore base e ∧
    trueScore base e ≤ highScore base e (k+1) ∧
    highScore base e (k+1) ≤ highScore base e k := by
  let subtotal (choose : Event → ℕ) : ℝ := ∑ i, (e i).weight * (choose (e i) : ℝ)
  have sum_mono (f g : Event → ℕ) (h : ∀ i, f (e i) ≤ g (e i)) :
      subtotal f ≤ subtotal g := by
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast h i) (hnonneg i)
  let low (k : ℕ) (event : Event) := (openingBounds event.history event.move k).2
  let high (k : ℕ) (event : Event) := (openingBounds event.history event.move k).1
  let exactOpen (event : Event) := needsOpen event.history event.move
  have opening (i : Fin n) := monotoneOpening (e i).history (e i).move k
  have hUpper := sum_mono (high k) (high (k+1)) fun i => (opening i).1
  have hExactUpper := sum_mono (high (k+1)) exactOpen fun i => (opening i).2.1
  have hLowerExact := sum_mono exactOpen (low (k+1)) fun i => (opening i).2.2.1
  have hLower := sum_mono (low (k+1)) (low k) fun i => (opening i).2.2.2
  exact ⟨sub_le_sub_left hLower _, sub_le_sub_left hLowerExact _,
    sub_le_sub_left hExactUpper _, sub_le_sub_left hUpper _⟩

/-- A certified relaxed optimum bounds every improvement over the incumbent. -/
theorem boundedGain {P : Type} (score optimistic : P → ℝ) (incumbent winner : P)
    (hupper : ∀ path, score path ≤ optimistic path)
    (hwin : ∀ path, optimistic path ≤ optimistic winner) :
    ∀ path, score path - score incumbent ≤ optimistic winner - score incumbent := by
  intro path
  exact sub_le_sub_right ((hupper path).trans (hwin path)) _

/-- A strict score increase cannot run forever on a finite alignment space. -/
theorem strictTermination {P : Type} [Finite P] (score : P → ℝ) :
    ¬ ∃ chain : ℕ → P, ∀ t, score (chain t) < score (chain (t+1)) := by
  rintro ⟨chain, increases⟩
  have increasing : StrictMono (score ∘ chain) := strictMono_nat_of_lt_succ increases
  exact not_injective_infinite_finite chain fun a b h => increasing.injective (congrArg score h)

end StrAlRefine
