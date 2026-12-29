module
public import WernQuartets.ForcedDefs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets.Masked

theorem input_sizes :
    input.length = 489 ∧ (childData false).length = 290 ∧ (childData true).length = 116 ∧
    (∀ q ∈ childData true, childInput.count q =
      if (q.1 ||| q.2) &&& 128 = 0 then 1 else 4) := by
  decide +kernel

def direct (n : ℕ) (Q : Data) (A x : ℕ) : Prop :=
  x ∈ moves n A 0 ∧ score Q A < score Q (A ^^^ x)

instance (n : ℕ) (Q : Data) (A x : ℕ) : Decidable (direct n Q A x) := by
  unfold direct
  infer_instance

/-- The second component is the bit to toggle. -/
def immediate : List (ℕ × ℕ) :=
  [(12,16), (13,16), (15,16), (28,32), (29,32), (31,32), (48,4),
   (60,1), (61,2), (63,64), (112,4), (124,1), (125,2), (448,64),
   (480,32), (496,16), (508,1), (509,2)]

def delayed : List (ℕ × ℕ) := [(3,4), (96,16), (384,512), (511,128)]

def reply (x : ℕ) : ℕ :=
  if x = 4 then 8 else if x = 8 then 4 else if x = 16 then 4 else
  if x = 128 then 256 else if x = 256 then 128 else
  if x = 512 then 1024 else 512

def indirect (A x : ℕ) : Prop :=
  x ∈ moves 11 A 0 ∧ ∀ y ∈ moves 11 A 0,
    score input (A ^^^ y) < score input (A ^^^ x) ∨
    (reply y ∈ moves 11 (A ^^^ y) y ∧ score input A < score input (A ^^^ y ^^^ reply y))

instance (A x : ℕ) : Decidable (indirect A x) := by
  unfold indirect
  infer_instance

def childImmediate : List (ℕ × ℕ) :=
  [(3,128), (12,16), (15,2), (31,2), (63,2), (96,128), (112,16), (124,64), (125,1)]

lemma direct_checks : ∀ z ∈ immediate, direct 11 input z.1 z.2 ∧
    direct 11 input (other 11 z.1) z.2 := by
  decide +kernel

lemma indirect_checks : ∀ z ∈ delayed, indirect z.1 z.2 ∧ indirect (other 11 z.1) z.2 := by
  decide +kernel

lemma child_checks : ∀ b : Bool, ∀ z ∈ childImmediate, direct 8 (childData b) z.1 z.2 ∧
    direct 8 (childData b) (other 8 z.1) z.2 := by
  decide +kernel

lemma split_checks : ∀ r : Fin 8, ∀ a ∈ edges r,
    (a = 127 ∧ (r = 5 ∨ r = 7)) ∨ a ∈ immediate.map Prod.fst ∨ a ∈ delayed.map Prod.fst := by
  decide +kernel

lemma child_split_checks : ∀ r : Fin 8, (r = 5 ∨ r = 7) →
    ∀ a ∈ childEdges r, a ∈ childImmediate.map Prod.fst := by
  decide +kernel

end WernQuartets.Masked
