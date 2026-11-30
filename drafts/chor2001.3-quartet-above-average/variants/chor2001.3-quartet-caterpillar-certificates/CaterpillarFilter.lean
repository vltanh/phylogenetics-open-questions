module

public import Mathlib.Tactic

@[expose] public section

namespace CaterpillarProjection

def between (a v b : ℕ) : ℕ :=
  if a < v ∧ v < b ∨ b < v ∧ v < a then 1 else 0

def separated (a b c d : ℕ) : ℕ :=
  if max a b < min c d ∨ max c d < min a b then 1 else 0

set_option maxHeartbeats 6000000 in
/-- The four endpoints contribute either zero or two interval incidences. -/
theorem interval_identity (a b c d : ℕ) (hd : [a,b,c,d].Nodup) :
    2 * separated a b c d + between a c b + between a d b +
      between c a d + between c b d = 2 := by
  simp [List.nodup_cons] at hd
  unfold separated between
  simp only [max_lt_iff, lt_min_iff]
  split_ifs <;> omega

theorem objective_centering (s w b v r load : ℤ)
    (interval : 2*s + load = 2*w) (complement : b + load = r)
    (total : v + 4*w = 3*r) : 2*(3*s-w) = 3*b-v := by omega

/-- Triple score for the two orders of a three-element block exchanged by reversal. -/
def blockRank (order : Fin 3 ≃ Fin 3) (reverse : Bool) (x : Fin 6) : ℕ :=
  if h : x.val < 3 then
    let i := (order ⟨x.val, h⟩).val
    if reverse then 2-i else i
  else x.val

def middleInBlock (order : Fin 3 ≃ Fin 3) (a v b : Fin 6) : ℕ :=
  let rank := blockRank order
  between (rank false a) (rank false v) (rank false b) +
    between (rank true a) (rank true v) (rank true b)

/-- For any triple meeting the block in at most two labels, reversal cancels every
effect of changing the internal order. Three external ranks suffice for this check. -/
theorem reversal_cancellation :
    ∀ order : Equiv.Perm (Fin 3), ∀ a v b : Fin 6, 3 ≤ a.val ∨ 3 ≤ v.val ∨ 3 ≤ b.val →
    middleInBlock order a v b = middleInBlock (Equiv.refl _) a v b := by
  decide +kernel

abbrev Pair := ℕ × ℕ

abbrev Cherries := List Pair

def factors : List (Pair × Pair × Pair) :=
  (List.range 5).map fun i =>
    ((5,i), ((i+1)%5,(i+4)%5), ((i+2)%5,(i+3)%5))

def votes : List (Pair × Pair) :=
  factors.flatMap fun (x,y,z) => [(x,y),(y,z),(x,z)]

def pairIs (p : Pair) (a b : ℕ) : Bool :=
  (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

def matchingIs (a b c d : ℕ) (p q : Pair) : Bool :=
  (pairIs p a b && pairIs q c d) || (pairIs p c d && pairIs q a b)

def sixLoad (a b c : ℕ) : ℕ :=
  ((List.range 6).map fun d => votes.countP fun (p,q) => matchingIs a d b c p q).sum

set_option maxRecDepth 8192 in
theorem six_loads_equal : ∀ a b c : Fin 6, [a,b,c].Nodup →
    sixLoad a b c = 1 := by decide +kernel

def cherryScore (p : Cherries) : ℕ :=
  votes.countP fun (s,t) => p.any fun e => pairIs e s.1 s.2 || pairIs e t.1 t.2

/-- All three ways to pair the remaining four leaves after choosing the partner of zero. -/
def completeMatching (x : ℕ) (xs : List ℕ) : List Cherries :=
  match xs with
  | [a,b,c,d] => [[(0,x),(a,b),(c,d)], [(0,x),(a,c),(b,d)], [(0,x),(a,d),(b,c)]]
  | _ => []

def sixMatchings : List Cherries :=
  [1,2,3,4,5].flatMap fun x => completeMatching x ([1,2,3,4,5].erase x)

theorem six_cherry_scores :
    (sixMatchings.map cherryScore).count 3 = 5 ∧
    (sixMatchings.map cherryScore).count 6 = 10 ∧ sixMatchings.length = 15 := by
  decide +kernel

/-- At least one seventh of block restrictions with three cherries gives m/105 excess. -/
theorem design_margin (blocks good : ℕ) (fraction : blocks ≤ 7*good) :
    36*(15*blocks) ≤ 105*(5*blocks+good) := by omega

end CaterpillarProjection
