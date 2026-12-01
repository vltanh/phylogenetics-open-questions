import RareRoute.Trace
import RareRoute.Trees

/-! A direct switching-contraction routine for the literal ladder.

The tree part has one vertex R_i above each added ear.  An unused S_i contracts
to its z_i edge of length 2.  At the retained hybrid-parent arc, either x moves
one edge farther down the ladder (its pending stem increases by one), or it
attaches to S_i. In the latter case, the entire lower hybrid chain has no sampled
descendant and is pruned. At the five-cycle the same operation attaches x at A
or C. This routine reads the retained literal graph arcs; `emittedRaw` is the
closed formula whose correctness is proved below.
-/

namespace RareRoute.Graph

open RareRoute.MTree
variable {k : ℕ}

/-- The tree remaining after x has exited above the current prefix. -/
def bare (second : Bool) : ℕ → RareRoute.MTree
  | 0 => .node 1 (cherryBase second) 2 (.leaf 2)
  | n+1 => .node 1 (bare second n) 2 (.leaf (n+4))

/-- Contract a prefix with its pending x-stem of length `stem`.
The branch is chosen by the actual retained incoming arc of H_n. -/
def pruneContract (second : Bool) (bits : Fin (k+1) → Bool) :
    (n : ℕ) → n ≤ k → ℕ → RareRoute.MTree
  | 0, _, stem =>
    match (selectedParentArc bits 0).src with
    | .aNode =>
      .node 1 (.node 1 (.node 1 (.leaf (specialLabel second))
        (stem+1) (.leaf 3)) 2 (.leaf (otherLabel second))) 2 (.leaf 2)
    | _ => .node 1 (cherryBase second) 1 (.node 1 (.leaf 2) (stem+1) (.leaf 3))
  | n+1, hn, stem =>
    let i : Fin k := ⟨n, by omega⟩
    match (selectedParentArc bits i.succ).src with
    | .hybrid _ =>
      .node 1 (pruneContract second bits n (by omega) (stem+1)) 2 (.leaf (n+4))
    | _ => .node 1 (bare second n) 1 (.node 1 (.leaf (n+4)) (stem+1) (.leaf 3))

theorem pruneContract_zero (second : Bool) (bits : Fin (k+1) → Bool)
    (h : 0 ≤ k) (stem : ℕ) :
    pruneContract second bits 0 h stem =
      if bits 0 then
        .node 1 (.node 1 (.node 1 (.leaf (specialLabel second))
          (stem+1) (.leaf 3)) 2 (.leaf (otherLabel second))) 2 (.leaf 2)
      else .node 1 (cherryBase second) 1 (.node 1 (.leaf 2) (stem+1) (.leaf 3)) := by
  cases hb : bits 0 <;> simp [pruneContract, selectedParentArc_zero, hb]

theorem pruneContract_succ (second : Bool) (bits : Fin (k+1) → Bool)
    (n : ℕ) (h : n+1 ≤ k) (stem : ℕ) :
    pruneContract second bits (n+1) h stem =
      if bits ⟨n+1, by omega⟩ then
        .node 1 (pruneContract second bits n (by omega) (stem+1)) 2 (.leaf (n+4))
      else .node 1 (bare second n) 1 (.node 1 (.leaf (n+4)) (stem+1) (.leaf 3)) := by
  let i : Fin k := ⟨n, by omega⟩
  have hi : i.succ = (⟨n+1, by omega⟩ : Fin (k+1)) := by apply Fin.ext; rfl
  cases hb : bits i.succ <;>
    simp [pruneContract, selectedParentArc_succ, i, hi, hb] at *

theorem grow_above_source (second : Bool) (metric source n : ℕ)
    (hsource : n+1 < source) :
    grow metric source n (base second metric source) = bare second n := by
  revert hsource
  induction n with
  | zero =>
    intro hsource
    have h0 : source ≠ 0 := by omega
    have h1 : source ≠ 1 := by omega
    simp [grow, base, h0, h1, bare]
  | succ n ih =>
    intro hsource
    have hne : source ≠ n+2 := by omega
    simpa [grow, hne, bare] using
      congrArg (fun t => RareRoute.MTree.node 1 t 2 (.leaf (n+4))) (ih (by omega))

/-- Exact agreement of the literal selected-arc contraction and the closed
metric-tree formula. The positive stem hypothesis avoids truncated subtraction. -/
theorem pruneContract_formula (second : Bool) (bits : Fin (k+1) → Bool)
    (n : ℕ) (hn : n ≤ k) (stem : ℕ) (hs : 1 ≤ stem) :
    pruneContract second bits n hn stem =
      grow (stem+n-1) (prefixExit bits n hn) n
        (base second (stem+n-1) (prefixExit bits n hn)) := by
  revert hn stem hs
  induction n with
  | zero =>
    intro hn stem hs
    have hlen : stem-1+2 = stem+1 := by omega
    cases hb : bits 0 <;>
      simp [pruneContract_zero, prefixExit_zero, hb, grow, base, hlen]
  | succ n ih =>
    intro hn stem hs
    let i : Fin (k+1) := ⟨n+1, by omega⟩
    have hmetric : stem+(n+1)-1 = stem+n := by omega
    have hmetric' : (stem+1)+n-1 = stem+n := by omega
    cases hb : bits i
    · have hexit : prefixExit bits (n+1) hn = n+2 := by
        simp [prefixExit_succ, i, hb]
      have hcontract : pruneContract second bits (n+1) hn stem =
          .node 1 (bare second n) 1 (.node 1 (.leaf (n+4)) (stem+1) (.leaf 3)) := by
        simp [pruneContract_succ, i, hb]
      rw [hcontract, hexit, hmetric]
      have hlow := grow_above_source second (stem+n) (n+2) n (by omega)
      have hlen : stem+n+1-n = stem+1 := by omega
      simp [grow, hlow, hlen]
    · have hexit : prefixExit bits (n+1) hn = prefixExit bits n (by omega) := by
        simp [prefixExit_succ, i, hb]
      have hcontract : pruneContract second bits (n+1) hn stem =
          .node 1 (pruneContract second bits n (by omega) (stem+1)) 2 (.leaf (n+4)) := by
        simp [pruneContract_succ, i, hb]
      have hbound := prefixExit_bound bits n (by omega)
      have hne : prefixExit bits n (by omega) ≠ n+2 := by omega
      rw [hcontract, hexit, hmetric]
      have hlow := ih (by omega) (stem+1) (by omega)
      rw [hmetric'] at hlow
      simp [grow, hne, hlow]

theorem full_contraction_is_emittedRaw (second : Bool) (bits : Fin (k+1) → Bool) :
    pruneContract second bits k le_rfl 1 =
      emittedRaw second k (prefixExit bits k le_rfl) := by
  have h := pruneContract_formula second bits k le_rfl 1 (by omega)
  have hmetric : 1+k-1 = k := by omega
  simpa [hmetric, emittedRaw] using h

def contractedDisplay (second : Bool) (bits : Fin (k+1) → Bool) : Display :=
  display (pruneContract second bits k le_rfl 1)

theorem contractedDisplay_is_emitted (second : Bool) (bits : Fin (k+1) → Bool) :
    contractedDisplay second bits = emitted second k (prefixExit bits k le_rfl) := by
  simp [contractedDisplay, full_contraction_is_emittedRaw, emitted]

theorem nonrare_literal_contractions_agree (bits : Fin (k+1) → Bool)
    (h : ¬∀ i, bits i = true) :
    contractedDisplay false bits = contractedDisplay true bits := by
  rw [contractedDisplay_is_emitted, contractedDisplay_is_emitted]
  apply emitted_common
  exact fun hz => h ((terminalExit_eq_zero_iff bits).mp hz)

theorem rare_literal_contractions_distinct (bits : Fin (k+1) → Bool)
    (h : ∀ i, bits i = true) :
    contractedDisplay false bits ≠ contractedDisplay true bits := by
  rw [contractedDisplay_is_emitted, contractedDisplay_is_emitted,
    (terminalExit_eq_zero_iff bits).mpr h]
  exact emitted_rare_distinct k

end RareRoute.Graph
