import DegreeFour.Defs

namespace DegreeFour

lemma evaluate_gadget (r : Resolution) (a b tail : Tree) :
    evaluate (gadget r a b tail) =
      gadgetMessage r (evaluate a) (evaluate b) (evaluate tail) := by
  cases r <;> rfl

lemma neutral_message (r : Resolution) (s : State) (k : ℕ) :
    gadgetMessage r ⟨.both, 1⟩ ⟨.both, 1⟩ ⟨s, k⟩ = ⟨s, k + 2⟩ := by
  cases r <;> cases s <;> simp [gadgetMessage, join, intersect, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc]

lemma active_message (reverse : Bool) (r : Resolution) (k : ℕ) :
    (if reverse then gadgetMessage r ⟨.one, 0⟩ ⟨.zero, 0⟩ ⟨.one, k⟩
      else gadgetMessage r ⟨.zero, 0⟩ ⟨.one, 0⟩ ⟨.one, k⟩) =
      ⟨activeState reverse r, k + 1⟩ := by
  cases reverse <;> cases r <;>
    simp [gadgetMessage, join, intersect, activeState, favorable, Nat.add_comm]

lemma pair_message (r s : Resolution) (k : ℕ) :
    gadgetMessage r ⟨.zero, 0⟩ ⟨.one, 0⟩ ⟨activeState false s, k⟩ =
      ⟨pairState r s, k + 1⟩ := by
  cases r <;> cases s <;>
    simp [gadgetMessage, join, intersect, activeState, favorable, pairState,
      Nat.add_comm]

lemma neutral_spine (rs : List Resolution) :
    evaluate (neutralSpine rs) = ⟨.one, 2 * rs.length⟩ := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [neutralSpine, evaluate_gadget, ih]
      change gadgetMessage r ⟨.both, 1⟩ ⟨.both, 1⟩ ⟨.one, 2 * rs.length⟩ = _
      rw [neutral_message]
      congr 1
      simp [Nat.mul_add, Nat.add_comm]

/-- Exact state and score of one active gadget among arbitrarily many neutral ones. -/
lemma active_spine (reverse : Bool) (rs : List Resolution) (i : ℕ)
    (hi : i < rs.length) :
    evaluate (activeSpine reverse rs i) =
      ⟨activeState reverse rs[i], 2 * rs.length - 1⟩ := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
      cases i with
      | zero =>
          cases reverse with
          | false =>
              change evaluate (gadget r zeroPort onePort (neutralSpine rs)) = _
              rw [evaluate_gadget, neutral_spine]
              change gadgetMessage r ⟨.zero, 0⟩ ⟨.one, 0⟩ ⟨.one, 2 * rs.length⟩ = _
              rw [show gadgetMessage r ⟨.zero, 0⟩ ⟨.one, 0⟩ ⟨.one, 2 * rs.length⟩ =
                  ⟨activeState false r, 2 * rs.length + 1⟩ from active_message false r _]
              congr 1 <;> simp <;> omega
          | true =>
              change evaluate (gadget r onePort zeroPort (neutralSpine rs)) = _
              rw [evaluate_gadget, neutral_spine]
              change gadgetMessage r ⟨.one, 0⟩ ⟨.zero, 0⟩ ⟨.one, 2 * rs.length⟩ = _
              rw [show gadgetMessage r ⟨.one, 0⟩ ⟨.zero, 0⟩ ⟨.one, 2 * rs.length⟩ =
                  ⟨activeState true r, 2 * rs.length + 1⟩ from active_message true r _]
              congr 1 <;> simp <;> omega
      | succ i =>
          have hi' : i < rs.length := by simpa using hi
          simp only [activeSpine, evaluate_gadget]
          rw [ih i hi']
          change gadgetMessage r ⟨.both, 1⟩ ⟨.both, 1⟩
            ⟨activeState reverse rs[i], 2 * rs.length - 1⟩ = _
          rw [neutral_message]
          congr 1 <;> simp <;> omega

/-- Exact state and score for two active gadgets, including arbitrary gaps. -/
lemma pair_spine (rs : List Resolution) (i j : ℕ) (hij : i < j)
    (hj : j < rs.length) :
    evaluate (pairSpine rs i j) =
      ⟨pairState rs[i] rs[j], 2 * rs.length - 2⟩ := by
  induction rs generalizing i j with
  | nil => simp at hj
  | cons r rs ih =>
      cases j with
      | zero => omega
      | succ j =>
          have hj' : j < rs.length := by simpa using hj
          cases i with
          | zero =>
              simp only [pairSpine, evaluate_gadget]
              rw [active_spine false rs j hj']
              change gadgetMessage r ⟨.zero, 0⟩ ⟨.one, 0⟩
                ⟨activeState false rs[j], 2 * rs.length - 1⟩ = _
              rw [pair_message]
              congr 1 <;> simp <;> omega
          | succ i =>
              have hij' : i < j := by omega
              simp only [pairSpine, evaluate_gadget]
              rw [ih i j hij' hj']
              change gadgetMessage r ⟨.both, 1⟩ ⟨.both, 1⟩
                ⟨pairState rs[i] rs[j], 2 * rs.length - 2⟩ = _
              rw [neutral_message]
              congr 1 <;> simp <;> omega

/-- The actual binary vertex site has score 2n minus its B indicator. -/
theorem vertex_score (rs : List Resolution) (i : ℕ) (hi : i < rs.length) :
    score (vertexTree rs i) + (if rs[i] = .B then 1 else 0) = 2 * rs.length := by
  unfold score vertexTree
  simp only [evaluate]
  rw [active_spine true rs i hi]
  generalize hr : rs[i] = r
  have hn : 0 < rs.length := by omega
  cases r <;> simp [join, intersect, activeState, favorable] <;> omega

/-- The actual binary edge site charges one precisely when neither choice is A. -/
theorem edge_score (rs : List Resolution) (i j : ℕ) (hij : i < j)
    (hj : j < rs.length) :
    score (edgeTree rs i j) + 2 =
      2 * rs.length + (if rs[i] ≠ .A ∧ rs[j] ≠ .A then 1 else 0) := by
  unfold score edgeTree
  simp only [evaluate]
  rw [pair_spine rs i j hij hj]
  generalize hr : rs[i] = r
  generalize hs : rs[j] = s
  have hn : 2 ≤ rs.length := by omega
  cases r <;> cases s <;> simp [join, intersect, pairState] <;> omega

lemma vertex_identity {n : ℕ} (r : Assignment n) (i : Fin n) :
    (vertexScore r i : ℤ) = 2 * n - (if r i = .B then 1 else 0) := by
  have h := vertex_score (List.ofFn r) i.val (by simpa using i.isLt)
  simp only [List.length_ofFn, List.getElem_ofFn] at h
  change score (vertexTree (List.ofFn r) i.val) +
      (if r i = .B then 1 else 0) = 2 * n at h
  unfold vertexScore
  split_ifs <;> simp_all <;> omega

lemma edge_identity {n : ℕ} (r : Assignment n) (e : Fin n × Fin n)
    (he : e.1.val < e.2.val) :
    (edgeScore r e : ℤ) = 2 * n - 2 +
      (if r e.1 ≠ .A ∧ r e.2 ≠ .A then 1 else 0) := by
  have h := edge_score (List.ofFn r) e.1.val e.2.val he (by simpa using e.2.isLt)
  simp only [List.length_ofFn, List.getElem_ofFn] at h
  unfold edgeScore
  split_ifs <;> simp_all <;> omega

end DegreeFour
