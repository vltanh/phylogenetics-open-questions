module

public import LocusQuartets.KingmanBoundedSlots

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open Root (Split)

def Crown.incoming : Crown → ℕ
  | .triple s => arrivals s
  | .balanced s => arrivals s
  | .sequential a k b => arrivals a + (k+1) + arrivals b

def Limb.bound (l : Limb) := l.initial + arrivals l.path

/-- The species tree restricted to a triple or quartet, with the incoming
counts from its unmarked subtrees fixed. A single mark on the right is
already at the first meeting. A second marked pair can instead traverse
its own population path. -/
structure Schedule where
  left : Limb
  right : Limb
  above : Crown
  pair : 2 ≤ left.initial
  meeting : (above.marks = 3 ∧ 1 ≤ right.initial ∧ right.path = []) ∨
    (above.marks = 4 ∧ 2 ≤ right.initial)

def Schedule.capacity (s : Schedule) : Capacity :=
  ⟨s.left.bound + s.right.bound + s.above.incoming, by
    have := s.pair
    unfold Limb.bound
    omega⟩

def Schedule.internal (s : Schedule) := distance s.left s.right

variable (E : Numbering) (N : Capacity) (u : Split) (d : Horizon)

def slotCrown : Crown → Value
  | .triple s => slotTrace E (reward (m := 3) u) N s (slotFinish E N u 3 d)
  | .balanced s => slotTrace E (reward (m := 4) u) N s (slotFinish E N u 4 d)
  | .sequential a k b => slotTrace E (reward (m := 3) u) N a
      (addLineages (k+1) (slotTrace E (reward (m := 4) u) N b (slotFinish E N u 4 d)))

def slotRight (r : Limb) (V : Value) : Value where
  full n := (slotTrace E (reward (m := 2) u) N r.path (addLineages n V)).full r.initial
  score n := (slotTrace E (reward (m := 2) u) N r.path (addLineages n V)).score r.initial

theorem slotCrown_agrees (c : Crown) {B : ℕ} (hb : B + c.incoming ≤ N.val) :
    Agrees True c.marks B (slotCrown E N u d c) (crown N u d c) := by
  cases c with
  | triple s =>
    exact slotTrace_agrees E _ N s (by decide : 2 ≤ 3) hb
      (slotFinish_agrees E N u d (.inl rfl) hb)
  | balanced s =>
    exact slotTrace_agrees E _ N s (by decide : 2 ≤ 4) hb
      (slotFinish_agrees E N u d (.inr rfl) hb)
  | sequential a k b =>
    rw [Crown.incoming] at hb
    have h : B + arrivals a + (k+1) + arrivals b ≤ N.val := by omega
    have he := slotTrace_agrees E (reward (m := 4) u) N b (by decide) h
      (slotFinish_agrees E N u d (.inr rfl) h)
    exact slotTrace_agrees E (reward (m := 3) u) N a (by decide) (by omega)
      (he.addLineages (by omega))

theorem Agrees.limit {r m B b : ℕ} {P : Prop} {U V : Value}
    (h : Agrees True r B U V) (hb : b ≤ B) (hm : P → r ≤ m) :
    Agrees P m b U V :=
  ⟨fun n hn => h.full n (hn.trans hb),
    fun hp n hn hn' => h.score trivial n ((hm hp).trans hn) (hn'.trans hb)⟩

theorem right_agrees (s : Schedule) {U V : Value}
    (hc : s.left.bound + s.right.bound ≤ N.val)
    (h : Agrees True s.above.marks (s.left.bound + s.right.bound) U V) :
    Agrees True 2 s.left.bound (slotRight E N u s.right U) (right N u s.right V) := by
  have hb : s.right.initial + arrivals s.right.path ≤ N.val := by
    change s.right.bound ≤ N.val
    omega
  constructor
  · intro n hn
    have he : Agrees False 2 s.right.bound (addLineages n U) (addLineages n V) := by
      exact (h.limit (m := s.above.marks) (by omega) (fun _ => le_rfl)).addLineages False.elim
    exact (slotTrace_agrees E (reward (m := 2) u) N s.right.path (by decide) hb he).full _ le_rfl
  · intro _ n hn hn'
    rcases s.meeting with ⟨hm,hr,hs⟩|⟨hm,hr⟩
    · simp only [slotRight,right,hs,trace,slotTrace,addLineages]
      exact h.score trivial _ (by omega) (by unfold Limb.bound at *; omega)
    · have he : Agrees True 2 s.right.bound (addLineages n U) (addLineages n V) := by
        exact (h.limit (m := s.above.marks) (by omega) (fun _ => le_rfl)).addLineages (by omega)
      exact (slotTrace_agrees E (reward (m := 2) u) N s.right.path (by decide) hb he).score
        trivial s.right.initial hr le_rfl

/-- The expected completion indicator and its product with the contrast,
obtained from uniform draws of pairs on all occupied and inactive slots. -/
def experiment (s : Schedule) : Value :=
  let N := s.capacity
  slotTrace E (reward (m := 2) u) N s.left.path
    (slotRight E N u s.right (slotCrown E N u d s.above))

theorem experiment_agrees (s : Schedule) :
    Agrees True 2 s.left.initial (experiment E u d s)
      (limbs s.capacity u s.left s.right (crown s.capacity u d s.above)) := by
  have hN : s.left.bound + s.right.bound + s.above.incoming ≤ s.capacity.val := le_rfl
  have h := slotCrown_agrees E s.capacity u d s.above hN
  have hr := right_agrees E s.capacity u s (by omega) h
  exact slotTrace_agrees E (reward (m := 2) u) s.capacity s.left.path (by decide)
    (by change s.left.bound ≤ s.capacity.val; omega) hr

end LocusQuartets.Kingman.Bounded
