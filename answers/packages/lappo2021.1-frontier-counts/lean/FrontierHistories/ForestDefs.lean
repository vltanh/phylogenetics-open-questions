import FrontierHistories.Defs

namespace FrontierHistories

/-- A fixed rooted-forest decomposition. Joining forests retains their
distinct events, even when the two components have the same shape. -/
inductive Forest
  | empty
  | root (children : Forest)
  | join (left right : Forest)

namespace Forest

def size : Forest → ℕ
  | .empty => 0
  | .root f => f.size + 1
  | .join l r => l.size + r.size

def hookProduct : Forest → ℕ
  | .empty => 1
  | .root f => (f.size + 1) * f.hookProduct
  | .join l r => l.hookProduct * r.hookProduct

/-- The slots reserved for the left forest determine its interleaving with
the right forest, as in the schedule code of the NJ cone-count package. -/
def Slots (a b : ℕ) := {s : Finset (Fin (a + b)) // s.card = a}

/-- A root is forced after its children. Independent component orders are
combined by choosing the positions of the left order. -/
def Schedule : Forest → Type
  | .empty => Unit
  | .root f => f.Schedule
  | .join l r => Slots l.size r.size × l.Schedule × r.Schedule

noncomputable instance scheduleFintype : (f : Forest) → Fintype f.Schedule
  | .empty => inferInstanceAs (Fintype Unit)
  | .root f => scheduleFintype f
  | .join l r => by
    letI := scheduleFintype l
    letI := scheduleFintype r
    exact inferInstanceAs (Fintype ({s : Finset (Fin (l.size + r.size)) // s.card = l.size} ×
      l.Schedule × r.Schedule))

noncomputable def count (f : Forest) : ℕ := Fintype.card f.Schedule

end Forest

end FrontierHistories
