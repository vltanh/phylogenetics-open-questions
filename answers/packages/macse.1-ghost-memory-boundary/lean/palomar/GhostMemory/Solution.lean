import Mathlib

/-! Full independent proof-source replay. Uncompiled research draft. -/

-- BEGIN SOURCE Defs

/-!
A deliberately explicit ghost-transparent scoring model.  A ghost causes that
pair's whole column to be omitted; this rule is not asserted to be equivalent
to every biological interpretation of MACSE or Hein frameshifts.
-/
namespace GhostMemory

inductive Cell where
  | ghost | gap | residue
  deriving DecidableEq, Fintype

inductive Mode where
  | base | left | right
  deriving DecidableEq, Fintype

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Column (n : ℕ) := Fin n → Cell
abbrev State (n : ℕ) := Pair n → Mode

/-- `none` is transparent, including a double gap. -/
def pairEvent : Cell → Cell → Option Mode
  | .residue, .residue => some .base
  | .residue, .gap => some .left
  | .gap, .residue => some .right
  | _, _ => none

def event {n : ℕ} (c : Column n) (p : Pair n) : Option Mode :=
  pairEvent (c p.val.1) (c p.val.2)

def step {n : ℕ} (q : State n) (c : Column n) : State n :=
  fun p => (event c p).getD (q p)

def run {n : ℕ} (q : State n) : List (Column n) → State n
  | [] => q
  | c :: cs => run (step q c) cs

def initial {n : ℕ} : State n := fun _ => .base

structure Penalties (n : ℕ) where
  leftOpen : Pair n → ℕ
  rightOpen : Pair n → ℕ
  leftExtend : Pair n → ℕ
  rightExtend : Pair n → ℕ

def opening {n : ℕ} (w : Penalties n) (p : Pair n) : Mode → ℕ
  | .base => 0
  | .left => w.leftOpen p
  | .right => w.rightOpen p

def extension {n : ℕ} (w : Penalties n) (p : Pair n) : Mode → ℕ
  | .base => 0
  | .left => w.leftExtend p
  | .right => w.rightExtend p

def eventCost {n : ℕ} (w : Penalties n) (p : Pair n)
    (old : Mode) : Option Mode → ℕ
  | none => 0
  | some new => extension w p new + if old = new then 0 else opening w p new

def charge {n : ℕ} (w : Penalties n) (q : State n) (c : Column n) : ℕ :=
  ∑ p, eventCost w p (q p) (event c p)

def score {n : ℕ} (w : Penalties n) (q : State n) : List (Column n) → ℕ
  | [] => 0
  | c :: cs => charge w q c + score w (step q c) cs

/-- Write a chosen state to just one row pair. -/
def privateColumn {n : ℕ} (p : Pair n) (m : Mode) : Column n :=
  fun i => if i = p.val.1 then (if m = .right then .gap else .residue)
    else if i = p.val.2 then (if m = .left then .gap else .residue)
    else .ghost

/-- Zero-opening modes are continuation-equivalent to the base mode. -/
def canonical {n : ℕ} (w : Penalties n) (p : Pair n) (m : Mode) : Mode :=
  if opening w p m = 0 then .base else m

def canonicalState {n : ℕ} (w : Penalties n) (q : State n) : State n :=
  fun p => canonical w p (q p)

abbrev Relevant (n : ℕ) (w : Penalties n) (p : Pair n) :=
  {m : Mode // m = .base ∨ opening w p m ≠ 0}

abbrev CanonicalStates (n : ℕ) (w : Penalties n) :=
  (p : Pair n) → Relevant n w p

/-- The exact semantic requirement on any streaming continuation memory. -/
structure ContinuationMemory (n : ℕ) (w : Penalties n) (S : Type*) where
  encode : List (Column n) → S
  sufficient : ∀ h k, encode h = encode k → ∀ tail,
    score w (run initial h) tail = score w (run initial k) tail

end GhostMemory

-- END SOURCE Defs

-- BEGIN SOURCE Main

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

-- END SOURCE Main

-- BEGIN SOURCE Ordinary

/-!
The exact nonghost boundary.  Under double-gap erasure, the pair memory is
determined by comparisons of the rows' last-residue timestamps.  Conversely,
every such timestamp comparison is realized by a ghost-free column history.
No enumeration of ordered partitions is used in this file.
-/
namespace GhostMemory

def Ordinary {n : ℕ} (c : Column n) : Prop :=
  ∀ i, c i ≠ .ghost

def OrdinaryHistory {n : ℕ} (h : List (Column n)) : Prop :=
  ∀ c ∈ h, Ordinary c

def timeMode (a b : ℕ) : Mode :=
  if a = b then .base else if b < a then .left else .right

def timeState {n : ℕ} (τ : Fin n → ℕ) : State n :=
  fun p => timeMode (τ p.val.1) (τ p.val.2)

def stamp {n : ℕ} (t : ℕ) (τ : Fin n → ℕ) (c : Column n) : Fin n → ℕ :=
  fun i => if c i = .residue then t else τ i

def timestampsFrom {n : ℕ} (t : ℕ) (τ : Fin n → ℕ) :
    List (Column n) → Fin n → ℕ
  | [] => τ
  | c :: cs => timestampsFrom (t + 1) (stamp t τ c) cs

theorem timeMode_left_iff (a b : ℕ) :
    timeMode a b = .left ↔ b < a := by
  unfold timeMode
  split_ifs <;> simp_all <;> omega

theorem timeMode_right_iff (a b : ℕ) :
    timeMode a b = .right ↔ a < b := by
  unfold timeMode
  split_ifs <;> simp_all <;> omega

theorem timeMode_base_iff (a b : ℕ) :
    timeMode a b = .base ↔ a = b := by
  unfold timeMode
  split_ifs <;> simp_all

theorem ordinary_pair_timestamp (a b : Cell) (ha : a ≠ .ghost)
    (hb : b ≠ .ghost) (x y t : ℕ) (hx : x < t) (hy : y < t) :
    (pairEvent a b).getD (timeMode x y) =
      timeMode (if a = .residue then t else x)
        (if b = .residue then t else y) := by
  cases a <;> cases b <;>
    simp_all [pairEvent, timeMode, ne_of_lt hx, ne_of_gt hx,
      ne_of_lt hy, ne_of_gt hy, not_lt_of_ge (le_of_lt hx),
      not_lt_of_ge (le_of_lt hy)]

theorem ordinary_step {n : ℕ} (c : Column n) (τ : Fin n → ℕ) (t : ℕ)
    (hc : Ordinary c) (ht : ∀ i, τ i < t) :
    step (timeState τ) c = timeState (stamp t τ c) := by
  funext p
  exact ordinary_pair_timestamp (c p.val.1) (c p.val.2)
    (hc p.val.1) (hc p.val.2) (τ p.val.1) (τ p.val.2) t
    (ht p.val.1) (ht p.val.2)

theorem stamp_lt_succ {n : ℕ} (c : Column n) (τ : Fin n → ℕ) (t : ℕ)
    (ht : ∀ i, τ i < t) :
    ∀ i, stamp t τ c i < t + 1 := by
  intro i
  have hi := ht i
  unfold stamp
  split_ifs <;> omega

theorem ordinary_run {n : ℕ} (cs : List (Column n)) :
    ∀ (t : ℕ) (τ : Fin n → ℕ), OrdinaryHistory cs →
      (∀ i, τ i < t) →
      run (timeState τ) cs = timeState (timestampsFrom t τ cs) := by
  induction cs with
  | nil =>
      intro t τ hh ht
      rfl
  | cons c cs ih =>
      intro t τ hh ht
      have hc : Ordinary c := hh c (by simp)
      have hcs : OrdinaryHistory cs := by
        intro d hd
        exact hh d (by simp [hd])
      simp only [run, timestampsFrom]
      rw [ordinary_step c τ t hc ht]
      exact ih (t + 1) (stamp t τ c) hcs (stamp_lt_succ c τ t ht)

theorem ordinary_initial_run {n : ℕ} (cs : List (Column n))
    (hh : OrdinaryHistory cs) :
    run initial cs = timeState (timestampsFrom 1 (fun _ => 0) cs) := by
  have hz : timeState (fun _ : Fin n => 0) = initial := by
    funext p
    simp [timeState, timeMode, initial]
  rw [← hz]
  exact ordinary_run cs 1 (fun _ => 0) hh (by intro i; omega)

private theorem ordinary_run_append {n : ℕ} (q : State n)
    (a b : List (Column n)) :
    run q (a ++ b) = run (run q a) b := by
  induction a generalizing q with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.cons_append, run]
      exact ih (step q c)

/-- A literal ordinary column assigning timestamp `t` to its chosen rows. -/
def clockColumn {n : ℕ} (τ : Fin n → ℕ) (t : ℕ) : Column n :=
  fun i => if τ i = t then .residue else .gap

def clockHistory {n : ℕ} (τ : Fin n → ℕ) : ℕ → List (Column n)
  | 0 => []
  | b + 1 => clockHistory τ b ++ [clockColumn τ (b + 1)]

def clippedTime {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) : Fin n → ℕ :=
  fun i => if τ i ≤ b then τ i else 0

theorem clockColumn_ordinary {n : ℕ} (τ : Fin n → ℕ) (t : ℕ) :
    Ordinary (clockColumn τ t) := by
  intro i
  unfold clockColumn
  split_ifs <;> simp

theorem clockHistory_ordinary {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) :
    OrdinaryHistory (clockHistory τ b) := by
  induction b with
  | zero => simp [OrdinaryHistory, clockHistory]
  | succ b ih =>
      intro c hc
      simp only [clockHistory, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact ih c hc
      · subst c
        exact clockColumn_ordinary τ (b + 1)

theorem clippedTime_bound {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) :
    ∀ i, clippedTime τ b i < b + 1 := by
  intro i
  unfold clippedTime
  split_ifs <;> omega

theorem clock_stamp {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) :
    stamp (b + 1) (clippedTime τ b) (clockColumn τ (b + 1)) =
      clippedTime τ (b + 1) := by
  funext i
  by_cases h : τ i = b + 1
  · simp [stamp, clockColumn, clippedTime, h]
  · by_cases hle : τ i ≤ b
    · have hle' : τ i ≤ b + 1 := by omega
      simp [stamp, clockColumn, clippedTime, h, hle, hle']
    · have hle' : ¬ τ i ≤ b + 1 := by omega
      simp [stamp, clockColumn, clippedTime, h, hle, hle']

theorem clockHistory_run {n : ℕ} (τ : Fin n → ℕ) (b : ℕ) :
    run initial (clockHistory τ b) = timeState (clippedTime τ b) := by
  induction b with
  | zero =>
      have hz : clippedTime τ 0 = fun _ => 0 := by
        funext i
        unfold clippedTime
        split_ifs <;> omega
      simp only [clockHistory, run, hz]
      funext p
      simp [timeState, timeMode, initial]
  | succ b ih =>
      rw [clockHistory, ordinary_run_append, ih]
      simp only [run]
      rw [ordinary_step (clockColumn τ (b + 1)) (clippedTime τ b) (b + 1)
        (clockColumn_ordinary τ (b + 1)) (clippedTime_bound τ b)]
      rw [clock_stamp]

theorem ordinary_timeState_reachable {n : ℕ} (τ : Fin n → ℕ) (b : ℕ)
    (hb : ∀ i, τ i ≤ b) :
    run initial (clockHistory τ b) = timeState τ := by
  rw [clockHistory_run]
  have heq : clippedTime τ b = τ := by
    funext i
    simp [clippedTime, hb i]
  rw [heq]

/-- Exactly the timestamp comparison states are reachable without ghosts. -/
theorem ordinary_reachable_iff {n : ℕ} (q : State n) :
    (∃ h, OrdinaryHistory h ∧ run initial h = q) ↔
      ∃ τ : Fin n → ℕ, timeState τ = q := by
  constructor
  · rintro ⟨h, ho, hq⟩
    exact ⟨timestampsFrom 1 (fun _ => 0) h,
      (ordinary_initial_run h ho).symm.trans hq⟩
  · rintro ⟨τ, hq⟩
    let b := Finset.univ.sup τ
    have hb : ∀ i, τ i ≤ b := by
      intro i
      exact Finset.le_sup (Finset.mem_univ i)
    exact ⟨clockHistory τ b, clockHistory_ordinary τ b,
      (ordinary_timeState_reachable τ b hb).trans hq⟩

theorem timeState_no_strict_cycle {n : ℕ} (τ : Fin n → ℕ)
    (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    ¬ (timeState τ ⟨(i, j), hij⟩ = .left ∧
      timeState τ ⟨(j, k), hjk⟩ = .left ∧
      timeState τ ⟨(i, k), lt_trans hij hjk⟩ = .right) := by
  rintro ⟨ha, hb, hc⟩
  have ha' : τ j < τ i := (timeMode_left_iff (τ i) (τ j)).mp ha
  have hb' : τ k < τ j := (timeMode_left_iff (τ j) (τ k)).mp hb
  have hc' : τ i < τ k := (timeMode_right_iff (τ i) (τ k)).mp hc
  omega

theorem ordinary_no_strict_cycle {n : ℕ} (h : List (Column n))
    (ho : OrdinaryHistory h) (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    ¬ (run initial h ⟨(i, j), hij⟩ = .left ∧
      run initial h ⟨(j, k), hjk⟩ = .left ∧
      run initial h ⟨(i, k), lt_trans hij hjk⟩ = .right) := by
  rw [ordinary_initial_run h ho]
  exact timeState_no_strict_cycle _ i j k hij hjk

end GhostMemory

-- END SOURCE Ordinary

-- BEGIN SOURCE Merge

/-! Exact profile merging. Tokens may carry arbitrary amino-acid/nucleotide
payloads. `shape` gives the explicit ghost/gap/residue interpretation and
`extra` gives any nonnegative column-local substitution or event cost. -/
namespace GhostMemory

inductive Move (α β : Type*) where
  | left : α → Move α β
  | right : β → Move α β
  | both : α → β → Move α β

inductive Merges {α β : Type*} : List α → List β → List (Move α β) → Prop
  | nil : Merges [] [] []
  | left {a : α} {as : List α} {bs : List β} {ms : List (Move α β)} :
      Merges as bs ms → Merges (a :: as) bs (.left a :: ms)
  | right {b : β} {as : List α} {bs : List β} {ms : List (Move α β)} :
      Merges as bs ms → Merges as (b :: bs) (.right b :: ms)
  | both {a : α} {b : β} {as : List α} {bs : List β} {ms : List (Move α β)} :
      Merges as bs ms → Merges (a :: as) (b :: bs) (.both a b :: ms)

def moveCharge {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (m : Move α β) : ℕ := extra m + charge w q (shape m)

def mergeScore {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ) :
    State n → List (Move α β) → ℕ
  | _, [] => 0
  | q, m :: ms => moveCharge w shape extra q m +
      mergeScore w shape extra (step q (shape m)) ms

def bestMerge {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (as : List α) (bs : List β) : ℕ :=
  match as, bs with
  | [], [] => 0
  | a :: as, [] => moveCharge w shape extra q (.left a) +
      bestMerge w shape extra (step q (shape (.left a))) as []
  | [], b :: bs => moveCharge w shape extra q (.right b) +
      bestMerge w shape extra (step q (shape (.right b))) [] bs
  | a :: as, b :: bs =>
      min (moveCharge w shape extra q (.left a) +
        bestMerge w shape extra (step q (shape (.left a))) as (b :: bs))
      (min (moveCharge w shape extra q (.right b) +
        bestMerge w shape extra (step q (shape (.right b))) (a :: as) bs)
        (moveCharge w shape extra q (.both a b) +
        bestMerge w shape extra (step q (shape (.both a b))) as bs))
termination_by as.length + bs.length
decreasing_by all_goals (simp_wf <;> omega)

theorem mergeScore_decomposition {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (ms : List (Move α β)) :
    mergeScore w shape extra q ms = (ms.map extra).sum + score w q (ms.map shape) := by
  induction ms generalizing q with
  | nil => simp [mergeScore, score]
  | cons m ms ih =>
    simp [mergeScore, moveCharge, score, ih, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm]

/-- Every permitted merge has cost at least the concrete recurrence. -/
theorem bestMerge_le {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    {as : List α} {bs : List β} {ms : List (Move α β)}
    (h : Merges as bs ms) (q : State n) :
    bestMerge w shape extra q as bs ≤ mergeScore w shape extra q ms := by
  induction h generalizing q with
  | nil => simp [bestMerge, mergeScore]
  | @left a as bs ms h ih =>
    cases bs with
    | nil =>
      simpa [bestMerge, mergeScore] using
        Nat.add_le_add_left (ih (step q (shape (.left a))))
          (moveCharge w shape extra q (.left a))
    | cons b bs =>
      rw [bestMerge, mergeScore]
      exact le_trans (min_le_left _ _) (Nat.add_le_add_left
        (ih (step q (shape (.left a)))) (moveCharge w shape extra q (.left a)))
  | @right b as bs ms h ih =>
    cases as with
    | nil =>
      simpa [bestMerge, mergeScore] using
        Nat.add_le_add_left (ih (step q (shape (.right b))))
          (moveCharge w shape extra q (.right b))
    | cons a as =>
      rw [bestMerge, mergeScore]
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
        (Nat.add_le_add_left (ih (step q (shape (.right b))))
          (moveCharge w shape extra q (.right b)))
  | @both a b as bs ms h ih =>
    rw [bestMerge, mergeScore]
    exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
      (Nat.add_le_add_left (ih (step q (shape (.both a b))))
        (moveCharge w shape extra q (.both a b)))

/-- A traceback always attains the recurrence value. -/
theorem bestMerge_attained {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (as : List α) (bs : List β) :
    ∃ ms, Merges as bs ms ∧ bestMerge w shape extra q as bs =
      mergeScore w shape extra q ms := by
  cases as with
  | nil =>
    cases bs with
    | nil => exact ⟨[], .nil, by simp [bestMerge, mergeScore]⟩
    | cons b bs =>
      obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra
        (step q (shape (.right b))) [] bs
      refine ⟨.right b :: ms, .right hm, ?_⟩
      rw [bestMerge, mergeScore, hs]
  | cons a as =>
    cases bs with
    | nil =>
      obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra
        (step q (shape (.left a))) as []
      refine ⟨.left a :: ms, .left hm, ?_⟩
      rw [bestMerge, mergeScore, hs]
    | cons b bs =>
      let l := moveCharge w shape extra q (.left a) +
        bestMerge w shape extra (step q (shape (.left a))) as (b :: bs)
      let r := moveCharge w shape extra q (.right b) +
        bestMerge w shape extra (step q (shape (.right b))) (a :: as) bs
      let d := moveCharge w shape extra q (.both a b) +
        bestMerge w shape extra (step q (shape (.both a b))) as bs
      by_cases hl : l ≤ min r d
      · obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra
          (step q (shape (.left a))) as (b :: bs)
        refine ⟨.left a :: ms, .left hm, ?_⟩
        rw [bestMerge]
        change min l (min r d) = _
        rw [min_eq_left hl]
        simpa [l, mergeScore] using congrArg
          (fun x => moveCharge w shape extra q (.left a) + x) hs
      · have hnl : min r d ≤ l := le_of_lt (lt_of_not_ge hl)
        by_cases hr : r ≤ d
        · obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra
            (step q (shape (.right b))) (a :: as) bs
          refine ⟨.right b :: ms, .right hm, ?_⟩
          rw [bestMerge]
          change min l (min r d) = _
          rw [min_eq_right hnl, min_eq_left hr]
          simpa [r, mergeScore] using congrArg
            (fun x => moveCharge w shape extra q (.right b) + x) hs
        · obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra
            (step q (shape (.both a b))) as bs
          refine ⟨.both a b :: ms, .both hm, ?_⟩
          rw [bestMerge]
          change min l (min r d) = _
          rw [min_eq_right hnl, min_eq_right (le_of_lt (lt_of_not_ge hr))]
          simpa [d, mergeScore] using congrArg
            (fun x => moveCharge w shape extra q (.both a b) + x) hs
termination_by as.length + bs.length
decreasing_by all_goals (simp_wf <;> omega)

/-- Full optimality statement over actual profile interleavings. -/
theorem bestMerge_exact {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q : State n) (as : List α) (bs : List β) :
    IsLeast {c | ∃ ms, Merges as bs ms ∧ c = mergeScore w shape extra q ms}
      (bestMerge w shape extra q as bs) := by
  constructor
  · obtain ⟨ms, hm, hs⟩ := bestMerge_attained w shape extra q as bs
    exact ⟨ms, hm, hs⟩
  · rintro c ⟨ms, hm, rfl⟩
    exact bestMerge_le w shape extra hm q

/-- Row-preserving column concatenation for literal profile tokens. -/
def joinColumns {p q : ℕ} (a : Column p) (b : Column q) : Column (p + q) :=
  Fin.addCases a b

def profileShape {p q : ℕ} : Move (Column p) (Column q) → Column (p + q)
  | .left a => joinColumns a (fun _ => .gap)
  | .right b => joinColumns (fun _ => .gap) b
  | .both a b => joinColumns a b

/-- Correctness specialized to fixed, literal ghost-bearing profiles. -/
theorem profileMerge_exact {p q : ℕ} (w : Penalties (p + q))
    (extra : Move (Column p) (Column q) → ℕ)
    (a : List (Column p)) (b : List (Column q)) :
    IsLeast {c | ∃ ms, Merges a b ms ∧
      c = mergeScore w profileShape extra initial ms}
      (bestMerge w profileShape extra initial a b) :=
  bestMerge_exact w profileShape extra initial a b

/-- Canonical state merging preserves every literal merge score. -/
theorem mergeScore_canonical {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q r : State n) (h : canonicalState w q = canonicalState w r)
    (ms : List (Move α β)) :
    mergeScore w shape extra q ms = mergeScore w shape extra r ms := by
  rw [mergeScore_decomposition, mergeScore_decomposition,
    equal_canonical_scores w q r h]

/-- The recurrence may be memoized on canonical states, not raw states. -/
theorem bestMerge_canonical {n : ℕ} {α β : Type*} (w : Penalties n)
    (shape : Move α β → Column n) (extra : Move α β → ℕ)
    (q r : State n) (h : canonicalState w q = canonicalState w r)
    (as : List α) (bs : List β) :
    bestMerge w shape extra q as bs = bestMerge w shape extra r as bs := by
  obtain ⟨mq, hq, eq⟩ := bestMerge_attained w shape extra q as bs
  obtain ⟨mr, hr, er⟩ := bestMerge_attained w shape extra r as bs
  apply le_antisymm
  · calc
      bestMerge w shape extra q as bs ≤ mergeScore w shape extra q mr :=
        bestMerge_le w shape extra hr q
      _ = mergeScore w shape extra r mr := mergeScore_canonical w shape extra q r h mr
      _ = bestMerge w shape extra r as bs := er.symm
  · calc
      bestMerge w shape extra r as bs ≤ mergeScore w shape extra r mq :=
        bestMerge_le w shape extra hq r
      _ = mergeScore w shape extra q mq :=
        (mergeScore_canonical w shape extra q r h mq).symm
      _ = bestMerge w shape extra q as bs := eq.symm

theorem castAddPairOrder {p q : ℕ} (r : Pair p) :
    Fin.castAdd q r.val.1 < Fin.castAdd q r.val.2 :=
  r.property

theorem natAddPairOrder {p q : ℕ} (r : Pair q) :
    Fin.natAdd p r.val.1 < Fin.natAdd p r.val.2 :=
  Nat.add_lt_add_left r.property p

/-- Internal row pairs are not affected by profile-only padding columns. -/
def leftPair (p q : ℕ) (r : Pair p) : Pair (p + q) :=
  ⟨(Fin.castAdd q r.val.1, Fin.castAdd q r.val.2), castAddPairOrder r⟩

def rightPair (p q : ℕ) (r : Pair q) : Pair (p + q) :=
  ⟨(Fin.natAdd p r.val.1, Fin.natAdd p r.val.2), natAddPairOrder r⟩

theorem within_left_events {p q : ℕ} {as : List (Column p)}
    {bs : List (Column q)} {ms : List (Move (Column p) (Column q))}
    (h : Merges as bs ms) (r : Pair p) :
    ((ms.map (fun m => event (profileShape m) (leftPair p q r))).filterMap id) =
      ((as.map (fun c => event c r)).filterMap id) := by
  induction h with
  | nil => rfl
  | @left a as bs ms hm ih =>
    have he : event (profileShape (.left a : Move (Column p) (Column q)))
        (leftPair p q r) = event a r := by
      simp [profileShape, joinColumns, event, leftPair]
    simp only [List.map_cons, List.filterMap_cons, id_eq]
    rw [he]
    cases event a r <;> simpa using ih
  | @right b as bs ms hm ih =>
    simpa [profileShape, joinColumns, event, leftPair, pairEvent] using ih
  | @both a b as bs ms hm ih =>
    have he : event (profileShape (.both a b : Move (Column p) (Column q)))
        (leftPair p q r) = event a r := by
      simp [profileShape, joinColumns, event, leftPair]
    simp only [List.map_cons, List.filterMap_cons, id_eq]
    rw [he]
    cases event a r <;> simpa using ih

theorem within_right_events {p q : ℕ} {as : List (Column p)}
    {bs : List (Column q)} {ms : List (Move (Column p) (Column q))}
    (h : Merges as bs ms) (r : Pair q) :
    ((ms.map (fun m => event (profileShape m) (rightPair p q r))).filterMap id) =
      ((bs.map (fun c => event c r)).filterMap id) := by
  induction h with
  | nil => rfl
  | @left a as bs ms hm ih =>
    simpa [profileShape, joinColumns, event, rightPair, pairEvent] using ih
  | @right b as bs ms hm ih =>
    have he : event (profileShape (.right b : Move (Column p) (Column q)))
        (rightPair p q r) = event b r := by
      simp [profileShape, joinColumns, event, rightPair]
    simp only [List.map_cons, List.filterMap_cons, id_eq]
    rw [he]
    cases event b r <;> simpa using ih
  | @both a b as bs ms hm ih =>
    have he : event (profileShape (.both a b : Move (Column p) (Column q)))
        (rightPair p q r) = event b r := by
      simp [profileShape, joinColumns, event, rightPair]
    simp only [List.map_cons, List.filterMap_cons, id_eq]
    rw [he]
    cases event b r <;> simpa using ih

end GhostMemory

-- END SOURCE Merge
