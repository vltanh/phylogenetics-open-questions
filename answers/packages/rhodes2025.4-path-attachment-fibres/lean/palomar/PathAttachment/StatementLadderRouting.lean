module

public import PathAttachment.StatementRouting

@[expose] public section

noncomputable section

namespace PathAttachment

def routePrefix (w : ℕ → ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, w i

def prefixDistribution (w : ℕ → ℝ) (m i : ℕ) : ℝ :=
  if i < m then w i / routePrefix w m else 0

def ladderEpsilon (k : ℕ) (c : ℝ) : ℝ := c / (k + 1 : ℕ)

def ladderHeight (k : ℕ) (c : ℝ) (v : ℕ) : ℝ :=
  if v < k then 0 else ladderEpsilon k c * (v - k + 2 : ℕ)

def ladderProgram (k : ℕ) (hk : 0 < k) (w : ℕ → ℝ) (c : ℝ)
    (v : Fin (2 * k)) : RankedStep v :=
  if hsrc : v.val < k then .source
  else if hhyb : v.val + 1 < 2 * k then
    have lo : k ≤ v.val := Nat.le_of_not_lt hsrc
    have pos : 0 < v.val := Nat.lt_of_lt_of_le hk lo
    have pred : (if v.val = k then 0 else v.val - 1) < v.val := by
      split
      · exact pos
      · exact Nat.sub_lt pos Nat.one_pos
    have above : 1 < k := Nat.lt_of_add_lt_add_left
      (show k + 1 < k + k from (Nat.two_mul k) ▸
        Nat.lt_of_le_of_lt (Nat.add_le_add_right lo 1) hhyb)
    have prev : v.val - k + 1 < v.val :=
      (Nat.add_lt_add_left above (v.val-k)).trans_eq (Nat.sub_add_cancel lo)
    let p : Fin (2 * k) := ⟨if v.val = k then 0 else v.val - 1, Nat.lt_trans pred v.isLt⟩
    let q : Fin (2 * k) := ⟨v.val - k + 1, Nat.lt_trans prev v.isLt⟩
    .mix p q pred prev
      (ladderHeight k c v.val - ladderHeight k c p.val)
      (ladderHeight k c v.val - ladderHeight k c q.val)
      (routePrefix w q.val / routePrefix w (q.val + 1))
  else
    have bound : 2 ≤ 2*k := Nat.mul_le_mul_left 2 hk
    have pred : 2*k - 2 < v.val :=
      (Nat.sub_lt_iff_lt_add bound).mpr (Nat.lt_add_one_of_le (Nat.le_of_not_lt hhyb))
    let p : Fin (2 * k) := ⟨2 * k - 2, Nat.lt_trans pred v.isLt⟩
    .pass p pred
      (ladderHeight k c v.val - ladderHeight k c p.val)

def stepMean {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (M : Fin N → ℝ) (v : Fin N) : ℝ :=
  match P v with
  | .source => 0
  | .pass p _ len => len + M p
  | .mix p q _ _ lenP lenQ gamma => gamma * (lenP + M p) + (1 - gamma) * (lenQ + M q)

def stepMass {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (F : Fin N → ℝ) (s v : Fin N) : ℝ :=
  match P v with
  | .source => if s = v then 1 else 0
  | .pass p _ _ => F p
  | .mix p q _ _ _ _ gamma => gamma * F p + (1 - gamma) * F q

def ladderDistribution (k : ℕ) (w : ℕ → ℝ) (v i : ℕ) : ℝ :=
  if v < k then (if i = v then 1 else 0)
  else if v + 1 < 2 * k then prefixDistribution w (v - k + 2) i
  else prefixDistribution w k i

def ladderSink (k : ℕ) (hk : 0 < k) : Fin (2 * k) := ⟨2 * k - 1,
  Nat.sub_lt (Nat.mul_pos (by decide) hk) Nat.one_pos⟩

def Route.AllLengths {ι : Type*} : Route ι → ℝ → Prop
  | .source _, c => c = 0
  | .pass len r, c => r.AllLengths (c - len)
  | .mix _ r s, c => r.AllLengths c ∧ s.AllLengths c

def stepLengths {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (H : Fin N → ℝ) (v : Fin N) : Prop :=
  match P v with
  | .source => H v = 0
  | .pass p _ len => H v - len = H p
  | .mix p q _ _ lenP lenQ _ => H v - lenP = H p ∧ H v - lenQ = H q

end PathAttachment
