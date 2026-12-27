import PathAttachment.StatementRouting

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
    let p : Fin (2 * k) := ⟨if v.val = k then 0 else v.val - 1, by
      split_ifs <;> have := v.isLt <;> omega⟩
    let q : Fin (2 * k) := ⟨v.val - k + 1, by have := v.isLt; omega⟩
    .mix p q (by dsimp [p]; split_ifs <;> omega) (by dsimp [q]; omega)
      (ladderHeight k c v.val - ladderHeight k c p.val)
      (ladderHeight k c v.val - ladderHeight k c q.val)
      (routePrefix w q.val / routePrefix w (q.val + 1))
  else
    let p : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
    .pass p (by have := v.isLt; dsimp [p]; omega)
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

def ladderSink (k : ℕ) (hk : 0 < k) : Fin (2 * k) := ⟨2 * k - 1, by omega⟩

/-- The literal ranked ladder has the prescribed independent-parent source
law and the same total off-backbone length c on average. Each edge length is
a strict positive difference of a node potential; therefore every complete
source-to-sink route in fact has total length c. -/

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
