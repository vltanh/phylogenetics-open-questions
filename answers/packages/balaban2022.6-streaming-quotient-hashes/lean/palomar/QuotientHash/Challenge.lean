module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace QuotientHash

inductive Base where
  | A | C | G | T
  deriving DecidableEq, Fintype

inductive Merge where
  | AC | AG | AT | CG
  deriving DecidableEq, Fintype

def complement : Base → Base
  | .A => .T
  | .C => .G
  | .G => .C
  | .T => .A

def replace (p : Merge) (b : Base) : Base :=
  match p, b with
  | .AC, .A => .C
  | .AG, .A => .G
  | .AT, .A => .T
  | .CG, .C => .G
  | _, _ => b

def digit (p : Merge) (b : Base) : Fin 3 :=
  match p, b with
  | .AC, .A | .AC, .C => 0
  | .AC, .G => 1
  | .AC, .T => 2
  | .AG, .A | .AG, .G => 0
  | .AG, .C => 1
  | .AG, .T => 2
  | .AT, .A | .AT, .T => 0
  | .AT, .C => 1
  | .AT, .G => 2
  | .CG, .C | .CG, .G => 0
  | .CG, .A => 1
  | .CG, .T => 2

def decode (p : Merge) (d : Fin 3) : Base :=
  match p, d.val with
  | .AC, 0 => .C
  | .AC, 1 => .G
  | .AC, _ => .T
  | .AG, 0 => .G
  | .AG, 1 => .C
  | .AG, _ => .T
  | .AT, 0 => .T
  | .AT, 1 => .C
  | .AT, _ => .G
  | .CG, 0 => .G
  | .CG, 1 => .A
  | .CG, _ => .T

def reverseComplement (w : List Base) : List Base :=
  (w.map complement).reverse

def radix : List (Fin 3) → ℕ
  | [] => 0
  | d :: w => d.val + 3 * radix w

/-- The length component distinguishes words of different lengths. -/
def key (w : List (Fin 3)) : ℕ × ℕ := (w.length, radix w)

def twoStrands (S : Finset (List Base)) : Finset (List Base) :=
  S ∪ S.image reverseComplement

def projected (p : Merge) (S : Finset (List Base)) : Finset (List (Fin 3)) :=
  S.image (List.map (digit p))

def literalSet (p : Merge) (S : Finset (List Base)) : Finset (List Base) :=
  (twoStrands S).image (List.map (replace p))

def oneStrandLiteral (p : Merge) (S : Finset (List Base)) : Finset (List Base) :=
  S.image (List.map (replace p))

def encoded (p : Merge) (S : Finset (List Base)) : Finset (ℕ × ℕ) :=
  (projected p (twoStrands S)).image key

/-- One pass over a list of words, retaining both projected orientations. -/
def streamKeys (p : Merge) : List (List Base) → Finset (ℕ × ℕ)
  | [] => ∅
  | w :: ws => insert (key (w.map (digit p)))
      (insert (key ((reverseComplement w).map (digit p))) (streamKeys p ws))

def setStats {α : Type*} [DecidableEq α] (S T : Finset α) : ℕ × ℕ × ℕ × ℕ :=
  (S.card, T.card, (S ∩ T).card, (S ∪ T).card)

/-- Empty/empty is assigned 1; the source statistic concerns nonempty unions. -/
def jaccard {α : Type*} [DecidableEq α] (S T : Finset α) : ℚ :=
  if (S ∪ T).card = 0 then 1 else ((S ∩ T).card : ℚ) / (S ∪ T).card

end QuotientHash
-- END SHARED DEFINITIONS

namespace QuotientHashChallenge

open QuotientHash

theorem decode_digit (p : Merge) (b : Base) : decode p (digit p b) = replace p b := by
  sorry

theorem decode_injective (p : Merge) : Function.Injective (decode p) := by
  sorry

theorem digit_surjective (p : Merge) : Function.Surjective (digit p) := by
  sorry

theorem digit_eq_iff (p : Merge) (a b : Base) :
    digit p a = digit p b ↔ replace p a = replace p b := by
  sorry

theorem radix_lt (w : List (Fin 3)) : radix w < 3 ^ w.length := by
  sorry

theorem radix_injective_same_length {u v : List (Fin 3)}
    (hlen : u.length = v.length) (hcode : radix u = radix v) : u = v := by
  sorry

theorem key_injective : Function.Injective key := by
  sorry

theorem radix_append (u v : List (Fin 3)) :
    radix (u ++ v) = radix u + 3 ^ u.length * radix v := by
  sorry

theorem rolling_forward (old next : Fin 3) (tail : List (Fin 3)) :
    radix (tail ++ [next]) = radix (old :: tail) / 3 + next.val * 3 ^ tail.length := by
  sorry

theorem rolling_reverse (next last : Fin 3) (initial : List (Fin 3)) :
    radix (next :: initial) =
      (radix (initial ++ [last]) % 3 ^ initial.length) * 3 + next.val := by
  sorry

theorem key_eq_iff (p : Merge) (u v : List Base) :
    key (u.map (digit p)) = key (v.map (digit p)) ↔
      u.map (replace p) = v.map (replace p) := by
  sorry

theorem stats_image_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S T : Finset α) (f : α → β) (hf : Function.Injective f) :
    setStats (S.image f) (T.image f) = setStats S T := by
  sorry

theorem decode_projected (p : Merge) (S : Finset (List Base)) :
    (projected p (twoStrands S)).image (List.map (decode p)) = literalSet p S := by
  sorry

theorem exact_statistics (p : Merge) (S T : Finset (List Base)) :
    setStats (encoded p S) (encoded p T) = setStats (literalSet p S) (literalSet p T) := by
  sorry

theorem exact_jaccard (p : Merge) (S T : Finset (List Base)) :
    jaccard (encoded p S) (encoded p T) = jaccard (literalSet p S) (literalSet p T) := by
  sorry

theorem mem_streamKeys (p : Merge) (ws : List (List Base)) (x : ℕ × ℕ) :
    x ∈ streamKeys p ws ↔ ∃ w ∈ ws,
      x = key (w.map (digit p)) ∨ x = key ((reverseComplement w).map (digit p)) := by
  sorry

theorem stream_exact (p : Merge) (ws : List (List Base)) :
    streamKeys p ws = encoded p ws.toFinset := by
  sorry

theorem stream_merge (p : Merge) (us vs : List (List Base)) :
    streamKeys p (us ++ vs) = streamKeys p us ∪ streamKeys p vs := by
  sorry

theorem complement_descends_iff {α β : Type*} (q : α → β)
    (hq : Function.Surjective q) (c : α → α) :
    (∃ g : β → β, ∀ a, g (q a) = q (c a)) ↔
      ∀ a b, q a = q b → q (c a) = q (c b) := by
  sorry

theorem which_complements_descend (p : Merge) :
    (∃ g : Fin 3 → Fin 3, ∀ b, g (digit p b) = digit p (complement b)) ↔
      p = .AT ∨ p = .CG := by
  sorry

theorem strand_shortcut_counterexample :
    jaccard (literalSet .AC { [Base.A] }) (literalSet .AC { [Base.C] }) = 1 / 3 ∧
    jaccard (oneStrandLiteral .AC { [Base.A] })
      (oneStrandLiteral .AC { [Base.C] }) = 1 := by
  sorry

theorem alphabet_lower_bound {β : Type*} [Fintype β] (k : ℕ)
    (e : (Fin k → Fin 3) → β) (he : Function.Injective e) :
    3 ^ k ≤ Fintype.card β := by
  sorry

end QuotientHashChallenge
