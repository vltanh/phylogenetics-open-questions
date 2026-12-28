import Std

/-! The one-separator construction for positive parametric alignment.
Scores are natural numbers, which also covers rational weights after scaling. -/
namespace ParametricAlignment
open List

inductive Letter (α : Type) where
  | base (a : α)
  | other
  | sep
  deriving DecidableEq, Repr

open Letter
abbrev Word (α : Type) := List (Letter α)

def weight (w : α → Nat) (s : Nat) : Letter α → Nat
  | .base a => w a
  | .other | .sep => s

def mass (f : β → Nat) : List β → Nat
  | [] => 0
  | a :: l => f a + mass f l

@[simp] theorem mass_append (f : β → Nat) (x y : List β) :
    mass f (x ++ y) = mass f x + mass f y := by
  induction x with
  | nil => simp [mass]
  | cons a l ih => simp [mass, ih, Nat.add_assoc]

@[simp] theorem mass_replicate (f : β → Nat) (n : Nat) (a : β) :
    mass f (replicate n a) = n * f a := by
  induction n with
  | zero => simp [mass]
  | succ n ih => simp [replicate_succ, mass, ih, Nat.succ_mul, Nat.add_mul, Nat.add_comm]

theorem mass_mono {x y : List β} (f : β → Nat) (h : x <+ y) :
    mass f x ≤ mass f y := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [mass]; omega
  | cons₂ a _ ih => simp only [mass]; omega

def indicator : Letter α → Nat
  | .sep => 1
  | _ => 0

abbrev guards (y : Word α) := mass indicator y

/- The state counts separators since the last base. An 'other' is legal
only when the preceding base is at least B separators away. -/
def step (c : Nat) : Letter α → Nat
  | .base _ => 0
  | .other => c
  | .sep => c + 1

def Safe (B c : Nat) : Word α → Prop
  | [] => True
  | a :: y => (a = .other → B ≤ c) ∧ Safe B (step c a) y

abbrev finish (c : Nat) (y : Word α) := y.foldl step c

theorem safe_append (B c : Nat) (u v : Word α) :
    Safe B c (u ++ v) ↔ Safe B c u ∧ Safe B (finish c u) v := by
  induction u generalizing c with
  | nil => simp [Safe, finish]
  | cons a u ih => simp [Safe, finish, ih, and_assoc]

private theorem safe_other_mem (B c : Nat) {y : Word α}
    (h : Safe B c y) (hm : other ∈ y) : B ≤ c + guards y := by
  induction y generalizing c with
  | nil => simp at hm
  | cons a y ih =>
    rcases h with ⟨hc, ht⟩
    rcases List.mem_cons.mp hm with he | hm
    · subst a; have := hc rfl; simp [guards, mass, indicator]; omega
    · have := ih (c := step c a) ht hm
      cases a <;> simp [step, guards, mass, indicator] at * <;> omega

private theorem safe_cross (B c : Nat) {x : α} {y : Word α}
    (h : Safe B c y) (hc : [base x, other] <+ y) : B ≤ guards y := by
  induction y generalizing c with
  | nil => cases hc
  | cons a y ih =>
    rcases h with ⟨_, ht⟩
    cases hc with
    | cons _ hs =>
      have := ih (c := step c a) ht hs
      simp only [guards, mass] at *; omega
    | cons₂ _ hs =>
      have hm := List.singleton_sublist.mp hs
      simpa [guards, mass, indicator, step] using safe_other_mem B 0 ht hm

structure Block (α : Type) where
  bases : List α
  copies : Nat

def leftPart (g : Block α) : Word α := g.bases.map base
def rightPart (g : Block α) : Word α := replicate g.copies other
abbrev bars (B : Nat) : Word α := replicate B sep

def upper (B : Nat) : List (Block α) → Word α
  | [] => []
  | g :: gs => (leftPart g ++ rightPart g) ++ (bars B ++ upper B gs)

def lower (B : Nat) : List (Block α) → Word α
  | [] => []
  | g :: gs => rightPart g ++ (leftPart g ++ (bars B ++ lower B gs))

def best (w : α → Nat) (s : Nat) (g : Block α) :=
  max (mass (weight w s) (leftPart g)) (g.copies * s)

def total (w : α → Nat) (s : Nat) : List (Block α) → Nat
  | [] => 0
  | g :: gs => best w s g + total w s gs

private theorem safe_bars (B c n : Nat) : Safe B c (bars n : Word α) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih => simp [bars, replicate_succ, Safe, ih, step] at *

private theorem finish_bars (c n : Nat) :
    finish c (bars n : Word α) = c + n := by
  induction n generalizing c with
  | zero => simp [finish, bars]
  | succ n ih =>
    change finish c (replicate (n+1) sep : Word α) = _
    rw [replicate_succ]
    change finish (c+1) (bars n : Word α) = _
    rw [ih]; omega

private theorem safe_bases (B c : Nat) (a : List α) : Safe B c (a.map base) := by
  induction a generalizing c with
  | nil => trivial
  | cons x a ih => simp [Safe, step, ih]

private theorem safe_others (B c n : Nat) (h : B ≤ c) :
    Safe B c (replicate n (other : Letter α)) := by
  induction n with
  | zero => trivial
  | succ n ih => simp [replicate_succ, Safe, step, ih, h]

private theorem safe_lower_tail (B c t : Nat) (gs : List (Block α)) (hc : B ≤ c) :
    Safe B c (lower B gs ++ bars t) := by
  induction gs generalizing c with
  | nil => exact safe_bars B c t
  | cons g gs ih =>
    simp only [lower, append_assoc, safe_append]
    refine ⟨safe_others B c g.copies hc, safe_bases _ _ _, safe_bars _ _ _, ?_⟩
    have hh := ih (c := finish (finish (finish c (rightPart g)) (leftPart g)) (bars B : Word α))
      (by rw [finish_bars]; omega)
    exact (safe_append ..).mp hh

private theorem bound_payload {w : α → Nat} {s B c : Nat} {g : Block α} {z y : Word α}
    (hcap : g.copies ≤ B) (h : Safe B c y) (hz : z <+ y)
    (hu : z <+ leftPart g ++ rightPart g) :
    mass (weight w s) z ≤ best w s g + guards y * s := by
  obtain ⟨p, r, rfl, hp, hr⟩ := sublist_append_iff.mp hu
  obtain ⟨k, hk, rfl⟩ := sublist_replicate_iff.mp hr
  have hpos := mass_mono (weight w s) hp
  have hneg := Nat.mul_le_mul_right s hk
  simp only [mass_append, mass_replicate, weight]
  unfold best
  cases p with
  | nil => simp only [mass, Nat.zero_add]; omega
  | cons a p =>
    cases k with
    | zero => simp only [Nat.zero_mul, Nat.add_zero]; omega
    | succ k =>
      have ha := hp.subset (List.mem_cons_self (a := a) (l := p))
      obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
      subst a
      have hpair : [base x, other] <+ (base x :: p) ++ replicate (k+1) other :=
        List.Sublist.append (singleton_sublist.mpr (by simp))
          (singleton_sublist.mpr (by simp [replicate_succ]))
      have hg := safe_cross B c h (hpair.trans hz)
      have hpay := Nat.mul_le_mul_right s (Nat.le_trans hk (Nat.le_trans hcap hg))
      omega

private theorem bound_bars {z y : Word α} (w : α → Nat) (s n : Nat)
    (hu : z <+ bars n) (hy : z <+ y) : mass (weight w s) z ≤ guards y * s := by
  obtain ⟨k, _, rfl⟩ := sublist_replicate_iff.mp hu
  have h := mass_mono indicator hy
  simp [indicator] at h
  simpa [weight, guards] using Nat.mul_le_mul_right s h

/- An arbitrary competing common subsequence splits the lower word into
disjoint slices. Each mixed upper block pays out of its own slice. -/
theorem upper_bound (w : α → Nat) (s B t c : Nat) (gs : List (Block α))
    (hc : ∀ g ∈ gs, g.copies ≤ B) {z y : Word α}
    (hs : Safe B c y) (hu : z <+ upper B gs ++ bars t) (hy : z <+ y) :
    mass (weight w s) z ≤ total w s gs + guards y * s := by
  induction gs generalizing c z y with
  | nil => simpa [total] using bound_bars w s t hu hy
  | cons g gs ih =>
    simp only [upper, append_assoc] at hu
    rw [← append_assoc (leftPart g) (rightPart g)] at hu
    obtain ⟨p, rest, rfl, hp, hrest⟩ := sublist_append_iff.mp hu
    obtain ⟨q, tail, rfl, hq, htail⟩ := sublist_append_iff.mp hrest
    obtain ⟨yp, yr, rfl, hpy, hry⟩ := append_sublist_iff.mp hy
    obtain ⟨yq, yt, rfl, hqy, hty⟩ := append_sublist_iff.mp hry
    obtain ⟨hsp, hsr⟩ := (safe_append ..).mp hs
    obtain ⟨_, hst⟩ := (safe_append ..).mp hsr
    have h1 := bound_payload (w := w) (s := s) (hc g (by simp)) hsp hpy hp
    have h2 := bound_bars w s B hq hqy
    have h3 := ih (c := _) (fun i hi => hc i (by simp [hi])) hst htail hty
    simp only [mass_append, guards, total, Nat.add_mul] at *
    omega

/-- A leading run in the upper word can only earn the weight of separators
in its disjoint slice of the lower word. -/
theorem prefixed_bound (w : α → Nat) (s B l r : Nat) (gs : List (Block α))
    (hc : ∀ g ∈ gs, g.copies ≤ B) {z : Word α}
    (hu : z <+ bars l ++ upper B gs) (hy : z <+ bars r ++ lower B gs) :
    mass (weight w s) z ≤ total w s gs + guards (bars r ++ lower B gs) * s := by
  obtain ⟨p, v, rfl, hp, hv⟩ := sublist_append_iff.mp hu
  obtain ⟨yp, yv, he, hpy, hvy⟩ := append_sublist_iff.mp hy
  have hs : Safe B B (bars r ++ lower B gs) := by
    apply (safe_append ..).mpr
    refine ⟨safe_bars .., ?_⟩
    have h := safe_lower_tail B (B+r) 0 gs (by omega)
    simpa [bars, finish_bars] using h
  rw [he] at hs
  have h1 := bound_bars w s l hp hpy
  have h2 := upper_bound w s B 0 _ gs hc ((safe_append ..).mp hs).2
    (by simpa [bars] using hv) hvy
  rw [he]
  simp only [mass_append, guards, Nat.add_mul] at *
  omega

private theorem guards_bases (p : List α) : guards (p.map base) = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih => simpa [guards, mass, indicator] using ih

theorem guards_lower (B : Nat) (gs : List (Block α)) :
    guards (lower B gs) = gs.length * B := by
  induction gs with
  | nil => simp [lower, guards, mass]
  | cons g gs ih =>
    have hb := guards_bases g.bases
    simp only [guards] at *
    simp [lower, rightPart, leftPart, bars, indicator, hb, ih, Nat.succ_mul, Nat.add_mul, Nat.add_comm]

theorem guards_upper (B : Nat) (gs : List (Block α)) :
    guards (upper B gs) = gs.length * B := by
  induction gs with
  | nil => simp [upper, guards, mass]
  | cons g gs ih =>
    have hb := guards_bases g.bases
    simp only [guards] at *
    simp [upper, rightPart, leftPart, bars, indicator, hb, ih, Nat.succ_mul, Nat.add_mul, Nat.add_comm]

def pick (w : α → Nat) (s : Nat) (g : Block α) : Word α :=
  if g.copies * s ≤ mass (weight w s) (leftPart g) then leftPart g else rightPart g

private theorem pick_score (w : α → Nat) (s : Nat) (g : Block α) :
    mass (weight w s) (pick w s g) = best w s g := by
  unfold pick best
  split
  · rename_i h; exact (Nat.max_eq_left h).symm
  · rename_i h; rw [Nat.max_eq_right (by omega : mass (weight w s) (leftPart g) ≤ _)]
    simp [rightPart, weight]

def witness (w : α → Nat) (s B : Nat) : List (Block α) → Word α
  | [] => []
  | g :: gs => pick w s g ++ (bars B ++ witness w s B gs)

theorem witness_feasible (w : α → Nat) (s B : Nat) (gs : List (Block α)) :
    witness w s B gs <+ upper B gs ∧ witness w s B gs <+ lower B gs := by
  induction gs with
  | nil => exact ⟨.refl _, .refl _⟩
  | cons g gs ih =>
    simp only [witness, upper, lower]
    rw [← append_assoc (rightPart g) (leftPart g)]
    have htop : pick w s g <+ leftPart g ++ rightPart g := by
      unfold pick; split
      · apply sublist_append_left
      · apply sublist_append_right
    have hbot : pick w s g <+ rightPart g ++ leftPart g := by
      unfold pick; split
      · apply sublist_append_right
      · apply sublist_append_left
    exact ⟨htop.append (ih.1.append_left _), hbot.append (ih.2.append_left _)⟩

theorem witness_score (w : α → Nat) (s B : Nat) (gs : List (Block α)) :
    mass (weight w s) (witness w s B gs) = total w s gs + (gs.length * B) * s := by
  induction gs with
  | nil => simp [witness, total, mass]
  | cons g gs ih =>
    simp only [witness, mass_append, pick_score, bars, mass_replicate, weight, ih,
      total, length_cons, Nat.succ_mul, Nat.add_mul]
    omega

/-- The exact weighted common-subsequence optimum, attained by an explicit
word. Unequal terminal runs permit pairwise distinct rows in the MSA lift. -/
theorem separator_formula (w : α → Nat) (s B t u : Nat) (htu : t ≤ u)
    (gs : List (Block α)) (hc : ∀ g ∈ gs, g.copies ≤ B) :
    let X := upper B gs ++ bars u
    let Y := lower B gs ++ bars t
    let V := total w s gs + (gs.length * B + t) * s
    (∃ z, z <+ X ∧ z <+ Y ∧ mass (weight w s) z = V) ∧
      ∀ z, z <+ X → z <+ Y → mass (weight w s) z ≤ V := by
  dsimp only
  constructor
  · have h := witness_feasible w s B gs
    refine ⟨witness w s B gs ++ bars t,
      h.1.append ((replicate_sublist_replicate _).mpr htu),
      h.2.append_right _, ?_⟩
    simp [bars, weight, witness_score, Nat.add_mul, Nat.add_assoc]
  · intro z hx hy
    have h := upper_bound w s B u B gs hc (safe_lower_tail B B t gs (by omega)) hx hy
    have hg := guards_lower B gs
    simp only [guards] at *
    simpa [hg, bars, indicator] using h

end ParametricAlignment
