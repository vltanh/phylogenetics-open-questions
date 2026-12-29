module

public import SoftwiredCounting.Defs
public import SoftwiredCounting.WeightDefs

@[expose] public section

namespace SoftwiredCounting

open SoftwiredAmplification

variable {n m : ℕ} (H : EdgeData n m)

/-- Characteristic functions of independent vertex sets in the source graph. -/
def independentAssignments : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun a => ∀ e : Fin m,
    ¬(a (H.left e) = true ∧ a (H.right e) = true))

abbrev Spin (n : ℕ) := Bool × (Fin n → Bool)

def triangleScore (p : Spin n) : ℕ :=
  ∑ e : Fin m, triangleWeight p.1 (p.2 (H.left e)) (p.2 (H.right e))

def normalizeSpin (p : Spin n) : Spin n :=
  (p.1, fun i => decide (p.2 i = p.1))

def replicatedEdgeEquiv (m k : ℕ) : ((Fin m × Fin 3) × Fin k) ≃ Fin (m * 3 * k) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin k))).trans finProdFinEquiv

def triangleLeft (e : Fin m) (t : Fin 3) : Fin (n + 1) :=
  if t.val = 0 then Fin.last n
  else if t.val = 1 then (H.left e).castSucc else (H.right e).castSucc

def triangleRight (e : Fin m) (t : Fin 3) : Fin (n + 1) :=
  if t.val = 0 then (H.left e).castSucc
  else if t.val = 1 then (H.right e).castSucc else Fin.last n

/-- One labelled triangle per source edge, with k parallel copies of each triangle edge. -/
def amplifiedData (k : ℕ) : EdgeData (n + 1) (m * 3 * k) where
  left e :=
    let p := (replicatedEdgeEquiv m k).symm e
    triangleLeft H p.1.1 p.1.2
  right e :=
    let p := (replicatedEdgeEquiv m k).symm e
    triangleRight H p.1.1 p.1.2
  distinct e := by
    suffices ∀ (e : Fin m) (t : Fin 3), triangleLeft H e t ≠ triangleRight H e t from this _ _
    intro e t
    fin_cases t
    · intro h
      have hv := congrArg Fin.val h
      have := (H.left e).isLt
      simp [triangleLeft, triangleRight] at hv
      omega
    · simpa [triangleLeft, triangleRight] using H.distinct e
    · intro h
      have hv := congrArg Fin.val h
      have := (H.right e).isLt
      simp [triangleLeft, triangleRight] at hv
      omega

end SoftwiredCounting
