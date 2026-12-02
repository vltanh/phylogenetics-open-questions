import GhostMemory.Defs

namespace GhostMemory

open scoped BigOperators

noncomputable section

/-- A private column really affects only its designated pair. -/
theorem private_event {n : ℕ} (p q : Pair n) (m : Mode) :
    event (privateColumn p m) q = if q = p then some m else none := by
  classical
  rcases p with ⟨⟨a, b⟩, hab⟩
  rcases q with ⟨⟨c, d⟩, hcd⟩
  have habne : a ≠ b := ne_of_lt hab
  by_cases hca : c = a
  · subst c
    by_cases hdb : d = b
    · subst d
      cases m <;> simp [event, privateColumn, pairEvent, habne, habne.symm]
    · have hda : d ≠ a := ne_of_gt hcd
      have hqp : (⟨(a, d), hcd⟩ : Pair n) ≠ ⟨(a, b), hab⟩ := by
        intro h
        exact hdb (congrArg (fun z : Pair n => z.val.2) h)
      cases m <;> simp [event, privateColumn, pairEvent, hdb, hda, habne, hqp]
  · have hqp : (⟨(c, d), hcd⟩ : Pair n) ≠ ⟨(a, b), hab⟩ := by
      intro h
      exact hca (congrArg (fun z : Pair n => z.val.1) h)
    by_cases hcb : c = b
    · subst c
      have hda : d ≠ a := by
        intro h
        subst d
        exact (lt_asymm hab hcd)
      have hdb : d ≠ b := ne_of_gt hcd
      cases m <;> simp [event, privateColumn, pairEvent, hca, hda, hdb, hqp]
    · cases m <;> simp [event, privateColumn, pairEvent, hca, hcb, hqp]

theorem private_step {n : ℕ} (q : State n) (p : Pair n) (m : Mode) :
    step q (privateColumn p m) = Function.update q p m := by
  funext r
  by_cases h : r = p
  · subst r
    simp [step, private_event]
  · simp [step, private_event, h, Function.update_apply]

theorem private_charge {n : ℕ} (w : Penalties n) (q : State n)
    (p : Pair n) (m : Mode) :
    charge w q (privateColumn p m) = eventCost w p (q p) (some m) := by
  classical
  unfold charge
  calc
    (∑ r, eventCost w r (q r) (event (privateColumn p m) r)) =
        eventCost w p (q p) (event (privateColumn p m) p) := by
      apply Finset.sum_eq_single p
      · intro r _ hr
        simp [private_event, hr, eventCost]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p))
    _ = eventCost w p (q p) (some m) := by simp [private_event]

def program {n : ℕ} (q : State n) : List (Column n) :=
  (Finset.univ : Finset (Pair n)).toList.map (fun p => privateColumn p (q p))

theorem run_private_list {n : ℕ} (ps : List (Pair n)) (target start : State n)
    (p : Pair n) :
    run start (ps.map (fun r => privateColumn r (target r))) p =
      if p ∈ ps then target p else start p := by
  classical
  induction ps generalizing start with
  | nil => simp [run]
  | cons r rs ih =>
    simp only [List.map_cons, run]
    rw [ih, private_step]
    by_cases hmem : p ∈ rs
    · simp [hmem]
    · by_cases heq : p = r
      · subst r
        simp [hmem]
      · simp [hmem, heq, Function.update_apply]

/-- Every pair-state vector is realized by an explicit stream of columns. -/
theorem run_program {n : ℕ} (target start : State n) :
    run start (program target) = target := by
  funext p
  simpa [program] using run_private_list
    (Finset.univ : Finset (Pair n)).toList target start p

theorem run_append {n : ℕ} (q : State n) (a b : List (Column n)) :
    run q (a ++ b) = run (run q a) b := by
  induction a generalizing q with
  | nil => rfl
  | cons c cs ih => simpa [run] using ih (step q c)

theorem score_append {n : ℕ} (w : Penalties n) (q : State n)
    (a b : List (Column n)) :
    score w q (a ++ b) = score w q a + score w (run q a) b := by
  induction a generalizing q with
  | nil => simp [score, run]
  | cons c cs ih => simp [score, run, ih, Nat.add_assoc]

/-- Transparent columns may be removed from a pair's event stream. -/
def scalarScore {n : ℕ} (w : Penalties n) (p : Pair n) :
    Mode → List (Option Mode) → ℕ
  | _, [] => 0
  | old, e :: es => eventCost w p old e + scalarScore w p (e.getD old) es

def visibleScore {n : ℕ} (w : Penalties n) (p : Pair n) :
    Mode → List Mode → ℕ
  | _, [] => 0
  | old, m :: ms => eventCost w p old (some m) + visibleScore w p m ms

theorem scalar_erasure {n : ℕ} (w : Penalties n) (p : Pair n)
    (old : Mode) (es : List (Option Mode)) :
    scalarScore w p old es = visibleScore w p old (es.filterMap id) := by
  induction es generalizing old with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [scalarScore, visibleScore, eventCost, ih]

/-- The scoring automaton computes exactly the sum of affine projected costs. -/
theorem score_projection {n : ℕ} (w : Penalties n) (q : State n)
    (cs : List (Column n)) :
    score w q cs = ∑ p, visibleScore w p (q p)
      ((cs.map (fun c => event c p)).filterMap id) := by
  classical
  have hs : ∀ (cs : List (Column n)) (q : State n),
      score w q cs = ∑ p, scalarScore w p (q p) (cs.map (fun c => event c p)) := by
    intro cs
    induction cs with
    | nil => intro q; simp [score, scalarScore]
    | cons c cs ih =>
      intro q
      simp only [score, List.map_cons, scalarScore]
      rw [ih]
      simp only [charge, step]
      rw [Finset.sum_add_distrib]
  rw [hs]
  apply Finset.sum_congr rfl
  intro p _
  exact scalar_erasure w p (q p) _

theorem canonical_idempotent {n : ℕ} (w : Penalties n) (p : Pair n) (m : Mode) :
    canonical w p (canonical w p m) = canonical w p m := by
  cases m <;>
    by_cases hl : w.leftOpen p = 0 <;>
    by_cases hr : w.rightOpen p = 0 <;>
    simp [canonical, opening, hl, hr]

theorem eventCost_canonical {n : ℕ} (w : Penalties n) (p : Pair n)
    (old : Mode) (e : Option Mode) :
    eventCost w p (canonical w p old) e = eventCost w p old e := by
  cases e with
  | none => rfl
  | some new =>
    cases old <;> cases new <;>
      by_cases hl : w.leftOpen p = 0 <;>
      by_cases hr : w.rightOpen p = 0 <;>
      simp [eventCost, canonical, opening, extension, hl, hr]

theorem charge_canonical {n : ℕ} (w : Penalties n) (q : State n) (c : Column n) :
    charge w (canonicalState w q) c = charge w q c := by
  classical
  unfold charge canonicalState
  apply Finset.sum_congr rfl
  intro p _
  exact eventCost_canonical w p (q p) (event c p)

theorem canonical_step {n : ℕ} (w : Penalties n) (q : State n) (c : Column n) :
    canonicalState w (step (canonicalState w q) c) =
      canonicalState w (step q c) := by
  funext p
  simp only [canonicalState, step]
  cases event c p <;> simp [canonical_idempotent]

theorem equal_canonical_scores {n : ℕ} (w : Penalties n) (q r : State n)
    (h : canonicalState w q = canonicalState w r) (cs : List (Column n)) :
    score w q cs = score w r cs := by
  induction cs generalizing q r with
  | nil => rfl
  | cons c cs ih =>
    have hc : charge w q c = charge w r c := by
      rw [← charge_canonical, h, charge_canonical]
    have hn : canonicalState w (step q c) = canonicalState w (step r c) := by
      rw [← canonical_step, h, canonical_step]
    simp only [score]
    rw [hc, ih _ _ hn]

/-- The two directional probes identify precisely the nonzero-opening modes. -/
theorem canonical_eq_of_probes {n : ℕ} (w : Penalties n) (p : Pair n)
    (a b : Mode)
    (hl : eventCost w p a (some .left) = eventCost w p b (some .left))
    (hr : eventCost w p a (some .right) = eventCost w p b (some .right)) :
    canonical w p a = canonical w p b := by
  cases a <;> cases b <;>
    simp_all [eventCost, canonical, opening, extension]

/-- Complete characterization of continuation equivalence, including zero costs. -/
theorem continuation_iff {n : ℕ} (w : Penalties n) (q r : State n) :
    (∀ cs, score w q cs = score w r cs) ↔
      canonicalState w q = canonicalState w r := by
  constructor
  · intro h
    funext p
    apply canonical_eq_of_probes w p (q p) (r p)
    · simpa [score, private_charge] using h [privateColumn p .left]
    · simpa [score, private_charge] using h [privateColumn p .right]
  · intro h cs
    exact equal_canonical_scores w q r h cs

theorem canonical_relevant {n : ℕ} (w : Penalties n) (p : Pair n)
    (m : Relevant n w p) : canonical w p m.val = m.val := by
  rcases m.property with h | h
  · simp [canonical, h, opening]
  · simp [canonical, h]

def canonicalMemory {n : ℕ} (w : Penalties n) (q : State n) : CanonicalStates n w :=
  fun p => ⟨canonical w p (q p), by
    unfold canonical
    by_cases h : opening w p (q p) = 0
    · simp [h]
    · simp [h]⟩

/-- The quotient is implementable as a sufficient continuation memory. -/
def optimalMemory {n : ℕ} (w : Penalties n) :
    ContinuationMemory n w (CanonicalStates n w) where
  encode h := canonicalMemory w (run initial h)
  sufficient h k heq tail := by
    apply (continuation_iff w _ _).2
    funext p
    exact congrArg (fun q : CanonicalStates n w => (q p).val) heq

/-- Every exact memory distinguishes all canonical state assignments. -/
theorem memory_injective {n : ℕ} (w : Penalties n) (S : Type*)
    (mem : ContinuationMemory n w S) :
    Function.Injective (fun q : CanonicalStates n w =>
      mem.encode (program (fun p => (q p).val))) := by
  intro q r heq
  have he : ∀ cs, score w (fun p => (q p).val) cs =
      score w (fun p => (r p).val) cs := by
    intro cs
    have hh := mem.sufficient _ _ heq cs
    simpa [run_program] using hh
  have hc := (continuation_iff w _ _).1 he
  funext p
  apply Subtype.ext
  have hh := congrFun hc p
  simpa only [canonicalState, canonical_relevant] using hh

theorem relevant_card {n : ℕ} (w : Penalties n) (p : Pair n) :
    Fintype.card (Relevant n w p) =
      1 + (if w.leftOpen p = 0 then 0 else 1) +
        (if w.rightOpen p = 0 then 0 else 1) := by
  classical
  change Fintype.card {m : Mode // m = .base ∨ opening w p m ≠ 0} = _
  rw [Fintype.card_subtype]
  have hu : (Finset.univ : Finset Mode) = {.base, .left, .right} := by decide
  rw [hu]
  by_cases hl : w.leftOpen p = 0
  · by_cases hr : w.rightOpen p = 0 <;>
      simp [Finset.filter_insert, Finset.filter_singleton, opening, hl, hr]
  · by_cases hr : w.rightOpen p = 0
    · simp [Finset.filter_insert, Finset.filter_singleton, opening, hl, hr]
    · have allModes (m : Mode) : m = .base ∨ opening w p m ≠ 0 := by
        cases m <;> simp [opening, hl, hr]
      rw [Finset.filter_true_of_mem (fun m _ => allModes m)]
      have card : ({Mode.base, .left, .right} : Finset Mode).card = 3 := by decide
      simp [hl, hr, card]

/-- Exact number of continuation classes for arbitrary directional opening costs. -/
theorem canonical_card {n : ℕ} (w : Penalties n) :
    Fintype.card (CanonicalStates n w) = ∏ p : Pair n,
      (1 + (if w.leftOpen p = 0 then 0 else 1) +
        (if w.rightOpen p = 0 then 0 else 1)) := by
  classical
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro p _
  exact relevant_card w p

/-- A lower bound on state count, not on the running time of arbitrary algorithms. -/
theorem memory_card_lower {n : ℕ} (w : Penalties n) (S : Type*) [Fintype S]
    (mem : ContinuationMemory n w S) :
    (∏ p : Pair n, (1 + (if w.leftOpen p = 0 then 0 else 1) +
      (if w.rightOpen p = 0 then 0 else 1))) ≤ Fintype.card S := by
  rw [← canonical_card w]
  exact Fintype.card_le_of_injective _ (memory_injective w S mem)

def pairSigmaEquiv (n : ℕ) : Pair n ≃ (Σ j : Fin n, Fin j.val) where
  toFun p := ⟨p.val.2, ⟨p.val.1.val, p.property⟩⟩
  invFun x := ⟨(⟨x.2.val, lt_trans x.2.isLt x.1.isLt⟩, x.1), x.2.isLt⟩
  left_inv := by rintro ⟨⟨i, j⟩, h⟩; rfl
  right_inv := by rintro ⟨j, i⟩; rfl

theorem pair_card (n : ℕ) : Fintype.card (Pair n) = n * (n - 1) / 2 := by
  rw [Fintype.card_congr (pairSigmaEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ x : Fin n, id x.val) = _
  rw [Fin.sum_univ_eq_sum_range id]
  exact Finset.sum_range_id n

/-- Uniform positive openings need exactly three states per unordered pair. -/
theorem positive_card {n : ℕ} (w : Penalties n)
    (hl : ∀ p, w.leftOpen p ≠ 0) (hr : ∀ p, w.rightOpen p ≠ 0) :
    Fintype.card (CanonicalStates n w) = 3 ^ (n * (n - 1) / 2) := by
  classical
  rw [canonical_card]
  simp only [hl, hr, if_false]
  norm_num only
  rw [Finset.prod_const, Finset.card_univ, pair_card]

/-- An all-ghost block is invisible, regardless of its length. -/
theorem ghost_block {n : ℕ} (q : State n) (k : ℕ) :
    run q (List.replicate k (fun _ => Cell.ghost)) = q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, run]
    have hs : step q (fun _ => Cell.ghost) = q := by
      funext p
      simp [step, event, pairEvent]
    rw [hs, ih]

/-- A zero-opening pair contributes no state factor; a fully active pair contributes three. -/
theorem supported_card {n : ℕ} (w : Penalties n) (active : Finset (Pair n))
    (hin : ∀ p ∈ active, w.leftOpen p ≠ 0 ∧ w.rightOpen p ≠ 0)
    (hout : ∀ p ∉ active, w.leftOpen p = 0 ∧ w.rightOpen p = 0) :
    Fintype.card (CanonicalStates n w) = 3 ^ active.card := by
  classical
  rw [canonical_card]
  have hf : ∀ p : Pair n,
      1 + (if w.leftOpen p = 0 then 0 else 1) +
        (if w.rightOpen p = 0 then 0 else 1) = if p ∈ active then 3 else 1 := by
    intro p
    by_cases h : p ∈ active
    · rcases hin p h with ⟨hl, hr⟩
      simp [h, hl, hr]
    · rcases hout p h with ⟨hl, hr⟩
      simp [h, hl, hr]
  simp_rw [hf]
  rw [Finset.prod_ite_mem]
  simp

/-- Label the cross-profile pairs without introducing same-profile pairs. -/
def crossPair (p q : ℕ) (x : Fin p × Fin q) : Pair (p + q) :=
  ⟨(⟨x.1.val, lt_of_lt_of_le x.1.isLt (Nat.le_add_right p q)⟩,
    ⟨p + x.2.val, Nat.add_lt_add_left x.2.isLt p⟩),
    show x.1.val < p + x.2.val from lt_of_lt_of_le x.1.isLt (Nat.le_add_right p x.2.val)⟩

theorem crossPair_injective (p q : ℕ) : Function.Injective (crossPair p q) := by
  intro x y h
  apply Prod.ext
  · apply Fin.ext
    simpa only [crossPair] using congrArg (fun z : Pair (p + q) => z.val.1.val) h
  · apply Fin.ext
    have hh : p + x.2.val = p + y.2.val := by
      simpa only [crossPair] using congrArg (fun z : Pair (p + q) => z.val.2.val) h
    exact Nat.add_left_cancel hh

def crossPairs (p q : ℕ) : Finset (Pair (p + q)) :=
  Finset.univ.image (crossPair p q)

theorem crossPairs_card (p q : ℕ) : (crossPairs p q).card = p * q := by
  classical
  rw [crossPairs, Finset.card_image_of_injective _ (crossPair_injective p q)]
  simp

theorem cross_profile_card (p q : ℕ) (w : Penalties (p + q))
    (hin : ∀ r ∈ crossPairs p q, w.leftOpen r ≠ 0 ∧ w.rightOpen r ≠ 0)
    (hout : ∀ r ∉ crossPairs p q, w.leftOpen r = 0 ∧ w.rightOpen r = 0) :
    Fintype.card (CanonicalStates (p + q) w) = 3 ^ (p * q) := by
  rw [supported_card w (crossPairs p q) hin hout, crossPairs_card]

/-- Repeated columns invisible to one pair preserve that pair's memory. -/
theorem run_invisible_repeat {n : ℕ} (q : State n) (c : Column n)
    (p : Pair n) (hc : event c p = none) (k : ℕ) :
    run q (List.replicate k c) p = q p := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, run]
    rw [ih]
    simp [step, hc]

/-- Identical windows of nonempty columns can hide a different required opening. -/
theorem no_fixed_window {n : ℕ} (w : Penalties n) (p : Pair n)
    (hp : w.leftOpen p ≠ 0) (k : ℕ) :
    ∃ a b : List (Column n), a.length = k + 1 ∧ b.length = k + 1 ∧
      a.drop 1 = b.drop 1 ∧
      (∀ c ∈ a, ∃ i, c i = .residue) ∧
      (∀ c ∈ b, ∃ i, c i = .residue) ∧
      score w (run initial a) [privateColumn p .left] ≠
        score w (run initial b) [privateColumn p .left] := by
  let wall : Column n := fun i => if i = p.val.1 then .ghost else .residue
  let tail : List (Column n) := List.replicate k wall
  have hwall : wall p.val.2 = .residue := by
    simp [wall, ne_of_gt p.property]
  have hwall_event : event wall p = none := by
    simp [event, wall, pairEvent]
  have htail : ∀ c ∈ tail, ∃ i, c i = .residue := by
    intro c hc
    have heq : c = wall := List.eq_of_mem_replicate hc
    subst c
    exact ⟨p.val.2, hwall⟩
  have hbase : privateColumn p .base p.val.1 = .residue := by
    simp [privateColumn]
  have hleft : privateColumn p .left p.val.1 = .residue := by
    simp [privateColumn]
  have hnonempty (d : Column n) (hd : d p.val.1 = .residue) :
      ∀ c ∈ d :: tail, ∃ i, c i = .residue := by
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · subst c
      exact ⟨p.val.1, hd⟩
    · exact htail c h
  have hrun (m : Mode) :
      run initial (privateColumn p m :: tail) p = m := by
    change run (step initial (privateColumn p m)) (List.replicate k wall) p = m
    rw [run_invisible_repeat _ wall p hwall_event k, private_step]
    simp
  refine ⟨privateColumn p .base :: tail, privateColumn p .left :: tail,
    by simp [tail], by simp [tail], rfl,
    hnonempty _ hbase, hnonempty _ hleft, ?_⟩
  simp only [score, Nat.add_zero, private_charge, hrun]
  simp [eventCost, opening, extension, hp]

end
end GhostMemory
