import Alignment

/-! Deterministic parts of the same-alphabet construction. A column records
whether the consumed positions belong to the common guard or a payload.
An alignment of equal-letter matches is represented after splitting every
unrewarded substitution into two single-sided columns. -/
namespace ParametricAlignment.DirectSum
open List

def Upper (w : α → Nat) (x y : List α) (v : Nat) : Prop :=
  ∀ z, z <+ x → z <+ y → mass w z ≤ v

def Optimal (w : α → Nat) (x y : List α) (v : Nat) : Prop :=
  Upper w x y v ∧ ∃ z, z <+ x ∧ z <+ y ∧ mass w z = v

variable {α : Type} {w : α → Nat} {x y : List α} {v : Nat}

private theorem skip_ne {a b : α} {z x : List α} (h : b :: z <+ a :: x)
    (hne : b ≠ a) : b :: z <+ x := by
  cases h with
  | cons _ h => exact h
  | cons₂ _ _ => exact (hne rfl).elim

private theorem upper_cons (h : Upper w x y v) (a : α) :
    Upper w (a :: x) (a :: y) (w a + v) := by
  intro z hx hy
  cases z with
  | nil => simp [mass]
  | cons b z =>
    by_cases hab : b = a
    · subst b
      have := h z (cons_sublist_cons.mp hx) (cons_sublist_cons.mp hy)
      simp only [mass]; omega
    · have := h _ (skip_ne hx hab) (skip_ne hy hab)
      omega

theorem upper_prefix (h : Upper w x y v) (p : List α) :
    Upper w (p ++ x) (p ++ y) (mass w p + v) := by
  induction p with
  | nil => simpa [mass] using h
  | cons a p ih =>
    simpa [mass, Nat.add_assoc] using upper_cons ih a

private theorem mass_rev (w : α → Nat) (z : List α) : mass w z.reverse = mass w z := by
  induction z with
  | nil => rfl
  | cons a z ih => simp [mass, ih, Nat.add_comm]

private theorem upper_rev (h : Upper w x y v) : Upper w x.reverse y.reverse v := by
  intro z hx hy
  have h' := h z.reverse (by simpa using hx.reverse) (by simpa using hy.reverse)
  simpa [mass_rev] using h'

/-- Common flanks add their full mass to the optimum, even if they use
letters of the payload. This covers an interval with one payload. -/
theorem common_flanks (h : Optimal w x y v) (p s : List α) :
    Optimal w (p ++ x ++ s) (p ++ y ++ s) (mass w p + v + mass w s) := by
  obtain ⟨hu, z, hx, hy, hv⟩ := h
  constructor
  · have h' := upper_rev (upper_prefix (upper_rev (upper_prefix hu p)) s.reverse)
    simpa [mass_rev, Nat.add_comm (mass w s)] using h'
  · exact ⟨p ++ z ++ s, (hx.append_left p).append_right s,
      (hy.append_left p).append_right s, by simp [hv, Nat.add_assoc]⟩

private theorem heavy_subseq [DecidableEq α] (a : α) (x : List α) :
    replicate (x.count a) a <+ x := by
  induction x with
  | nil => simp
  | cons b x ih =>
    by_cases h : b = a
    · subst b; simpa [replicate_succ] using ih.cons₂ a
    · simpa [List.count_cons, h, Ne.symm h] using ih.cons b

private theorem count_mass [DecidableEq α] (a : α) (x : List α) :
    mass (fun b => if b = a then 1 else 0) x = x.count a := by
  induction x with
  | nil => simp [mass]
  | cons b x ih =>
    by_cases h : b = a <;> simp [h, mass, ih, count_cons, Nat.add_comm]

/-- A weight vector supported on a single letter reads off the smaller count. -/
theorem one_letter_optimum [DecidableEq α] (a : α) (x y : List α) :
    Optimal (fun b => if b = a then 1 else 0) x y (min (x.count a) (y.count a)) := by
  constructor
  · intro z hx hy
    rw [count_mass]
    exact Nat.le_min.mpr ⟨hx.count_le a, hy.count_le a⟩
  · let t := min (x.count a) (y.count a)
    exact ⟨replicate t a, ((replicate_sublist_replicate a).mpr (Nat.min_le_left ..)).trans
        (heavy_subseq a x), ((replicate_sublist_replicate a).mpr (Nat.min_le_right ..)).trans
        (heavy_subseq a y), by simp [mass_replicate, t]⟩

private theorem sum_min_le (f g : β → Nat) (s : List β) :
    mass (fun b => min (f b) (g b)) s ≤ mass f s := by
  induction s with
  | nil => simp [mass]
  | cons a s ih => exact Nat.add_le_add (Nat.min_le_left ..) ih

private theorem sum_min_eq_left (f g : β → Nat) (s : List β) :
    mass (fun b => min (f b) (g b)) s = mass f s ↔ ∀ b ∈ s, f b ≤ g b := by
  induction s with
  | nil => simp [mass]
  | cons a s ih =>
    have ht := sum_min_le f g s
    simp only [mass, List.forall_mem_cons, ← ih]
    omega

/-- Equality in the one-letter test holds precisely when all component
inequalities point in the same direction, including ties. -/
theorem concordance_iff (f g : β → Nat) (s : List β) :
    mass (fun b => min (f b) (g b)) s = min (mass f s) (mass g s) ↔
      (∀ b ∈ s, f b ≤ g b) ∨ (∀ b ∈ s, g b ≤ f b) := by
  have hl := sum_min_eq_left f g s
  have hr := sum_min_eq_left g f s
  simp only [Nat.min_comm (g _) (f _)] at hr
  have h₁ := sum_min_le f g s
  have h₂ := sum_min_le g f s
  simp only [Nat.min_comm (g _) (f _)] at h₂
  rw [← hl, ← hr]
  omega

/-- Store the common following guard on the preceding block. Its value
may be empty, including on the last block. -/
structure Piece (α : Type) where
  top : List α
  bottom : List α
  gap : List α

def join (row : Piece α → List α) : List (Piece α) → List α
  | [] => []
  | b :: bs => row b ++ b.gap ++ join row bs

private theorem count_join [DecidableEq α] (a : α) (row : Piece α → List α)
    (ps : List (Piece α)) :
    (join row ps).count a = mass (fun b => (row b).count a) ps +
      mass (fun b => b.gap.count a) ps := by
  induction ps with
  | nil => rfl
  | cons b bs ih => simp [join, mass, count_append, ih]; omega

/-- Necessity tested on the actual assembled words, with any intervening
guards. Every letter has its own choice of the count inequality. -/
theorem necessary_counts [DecidableEq α] (ps : List (Piece α))
    (h : ∀ a : α, Optimal (fun b => if b = a then 1 else 0)
      (join Piece.top ps) (join Piece.bottom ps)
      (mass (fun b => b.gap.count a) ps +
       mass (fun b => min (b.top.count a) (b.bottom.count a)) ps)) (a : α) :
    (∀ b ∈ ps, b.top.count a ≤ b.bottom.count a) ∨
    (∀ b ∈ ps, b.bottom.count a ≤ b.top.count a) := by
  apply (concordance_iff (fun b : Piece α => b.top.count a) (fun b => b.bottom.count a) ps).mp
  have hfull := one_letter_optimum a (join Piece.top ps) (join Piece.bottom ps)
  obtain ⟨z, hx, hy, hz⟩ := hfull.2
  have hle := (h a).1 z hx hy
  obtain ⟨u, ux, uy, hu⟩ := (h a).2
  have hge := hfull.1 u ux uy
  rw [hz] at hle
  rw [hu] at hge
  simp only [count_join] at hle hge
  omega

private theorem mass_le_heavy [DecidableEq α] (w : α → Nat) (a : α) (τ : Nat)
    (h : ∀ b, b ≠ a → w b ≤ τ) (x : List α) :
    mass w x ≤ x.count a * w a + x.length * τ := by
  induction x with
  | nil => simp [mass]
  | cons b x ih =>
    by_cases hb : b = a
    · subst b; simp only [mass, count_cons_self, length_cons, Nat.succ_mul]; omega
    · have := h b hb
      simp [mass, count_cons, hb, Ne.symm hb, Nat.succ_mul] at *; omega

/-- On the side with fewer copies of the heaviest letter, matching all of
its copies incurs at most one second-largest weight per position. -/
theorem payload_deficit [DecidableEq α] (w : α → Nat) (a : α) (τ : Nat)
    (h : ∀ b, b ≠ a → w b ≤ τ) {x y : List α} (hc : x.count a ≤ y.count a)
    (hu : Upper w x y v) : mass w x ≤ v + x.length * τ := by
  have hy := ((replicate_sublist_replicate a).mpr hc).trans (heavy_subseq a y)
  have hv := hu _ (heavy_subseq a x) hy
  rw [mass_replicate] at hv
  have := mass_le_heavy w a τ h x
  omega

/-- All two-letter projections of complete tiles use the same orientation
bits, up to the names of the two letters. -/
def tiles (order : List α) : List Bool → List α
  | [] => []
  | b :: bs => (if b then order.reverse else order) ++ tiles order bs

theorem filter_tiles (keep : α → Bool) (order : List α) (bits : List Bool) :
    (tiles order bits).filter keep = tiles (order.filter keep) bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [tiles, filter_append, ih, filter_reverse]

/-- A competitor can cross a single guard between two repeated reversed
blocks and collect three runs, independently of the intervening letters. -/
theorem two_block_overlap (u v gap : List α) :
    let top := (u ++ v) ++ gap ++ (u ++ v)
    let bottom := (v ++ u) ++ gap ++ (v ++ u)
    (u ++ v ++ u) <+ top ∧ (u ++ v ++ u) <+ bottom := by
  dsimp only
  have h₁ : u <+ u ++ v := sublist_append_left ..
  have h₂ : u <+ v ++ u := sublist_append_right ..
  constructor
  · have mid : u <+ gap ++ (u ++ v) := (h₁.trans (sublist_append_right ..))
    exact (List.append_assoc (u ++ v) gap (u ++ v)).symm ▸ mid.append_left (u ++ v)
  · have mid : u <+ (v ++ u) ++ gap := h₂.trans (sublist_append_left ..)
    exact (List.append_assoc u v u).symm ▸ mid.append_right (v ++ u)

inductive Column (α : Type) where
  | upper (a : α) (guard : Bool)
  | lower (a : α) (guard : Bool)
  | both (a : α) (upperGuard lowerGuard : Bool)

def topWeight (w : α → Nat) : Column α → Nat
  | .upper a _ | .both a _ _ => w a
  | .lower _ _ => 0

def reward (w : α → Nat) : Column α → Nat
  | .both a _ _ => w a
  | _ => 0

def heavyGuard (heavy : α → Bool) : Column α → Nat
  | .upper a true | .both a true _ => (heavy a).toNat
  | _ => 0

def guardMatches (heavy : α → Bool) : Column α → Nat
  | .both a true true => (heavy a).toNat
  | _ => 0

def missed (heavy : α → Bool) : Column α → Nat
  | .upper a true => (heavy a).toNat
  | _ => 0

def lowerPayload : Column α → Nat
  | .lower _ false | .both _ _ false => 1
  | _ => 0

theorem guard_accounting (heavy : α → Bool) (cs : List (Column α)) :
    mass (heavyGuard heavy) cs ≤ mass (guardMatches heavy) cs +
      mass lowerPayload cs + mass (missed heavy) cs := by
  induction cs with
  | nil => simp [mass]
  | cons c cs ih =>
    have single : heavyGuard heavy c ≤ guardMatches heavy c + lowerPayload c + missed heavy c := by
      cases c with
      | upper a u => cases u <;> simp [heavyGuard, guardMatches, lowerPayload, missed]
      | lower a l => cases l <;> simp [heavyGuard, guardMatches, lowerPayload, missed]
      | both a u l => cases u <;> cases l <;> cases hh : heavy a <;>
          simp [heavyGuard, guardMatches, lowerPayload, missed, hh]
    simp only [mass]; omega

theorem lost_weight (w : α → Nat) (heavy : α → Bool) (τ : Nat)
    (hτ : ∀ a, heavy a = true → τ ≤ w a) (cs : List (Column α)) :
    mass (reward w) cs + mass (missed heavy) cs * τ ≤ mass (topWeight w) cs := by
  induction cs with
  | nil => simp [mass]
  | cons c cs ih =>
    have single : reward w c + missed heavy c * τ ≤ topWeight w c := by
      cases c with
      | upper a u =>
        cases u <;> cases hh : heavy a <;> simp [reward, missed, topWeight, hh, hτ]
      | lower a l => simp [reward, missed, topWeight]
      | both a u l => simp [reward, missed, topWeight]
    simp only [mass, Nat.add_mul]; omega

/-- Once a pair projection loses two payload lengths of guard-to-guard
matches, cross-matches cannot recover enough weight to beat the local optima. -/
theorem crowded_bound (w : α → Nat) (heavy : α → Bool) (τ S v : Nat)
    (hτ : ∀ a, heavy a = true → τ ≤ w a) (cs : List (Column α))
    (hguard : mass (guardMatches heavy) cs + 2 * S ≤ mass (heavyGuard heavy) cs)
    (hsize : mass lowerPayload cs ≤ S)
    (hlocal : mass (topWeight w) cs ≤ v + S * τ) : mass (reward w) cs ≤ v := by
  have ha := guard_accounting heavy cs
  have hmiss : S ≤ mass (missed heavy) cs := by omega
  have hm := Nat.mul_le_mul_right τ hmiss
  have := lost_weight w heavy τ hτ cs
  omega

end ParametricAlignment.DirectSum
