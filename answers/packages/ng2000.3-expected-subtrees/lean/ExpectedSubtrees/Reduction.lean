import ExpectedSubtrees.Trees
import ExpectedSubtrees.Coloring

set_option linter.unusedSectionVars false

namespace ExpectedSubtrees

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev TargetTree (n : Nat) := BTree (Label (3*n+1))

def gateIndex (n : Nat) : Fin (3*n+1) := ⟨0,by omega⟩

def variableIndex {n : Nat} (v : Fin n) (c : Fin 3) : Fin (3*n+1) :=
  ⟨3*v.val+c.val+1,by omega⟩

theorem variable_ne_gate {n : Nat} (v : Fin n) (c : Fin 3) :
    variableIndex v c ≠ gateIndex n := by
  intro h
  have := congrArg Fin.val h
  simp only [variableIndex,gateIndex] at this
  omega

theorem variableIndex_injective {n : Nat} (u v : Fin n) (c d : Fin 3)
    (h : variableIndex u c = variableIndex v d) : u = v ∧ c = d := by
  have he := congrArg Fin.val h
  simp only [variableIndex] at he
  have hu := u.isLt
  have hv := v.isLt
  have hc := c.isLt
  have hd := d.isLt
  constructor <;> apply Fin.ext <;> omega

def sepTree {m : Nat} (i j : Fin m) (p q r : Fin 3) : BTree (Label m) :=
  .fork (.fork (.leaf (lab i p)) (.leaf (lab i q))) (.leaf (lab j r))

theorem display_sep {m : Nat} (T : BTree (Label m)) (i j : Fin m)
    (hij : i ≠ j) (p q r : Fin 3) (hpq : p ≠ q) :
    T.Displays (sepTree i j p q r) ↔ T.Trip (lab i p) (lab i q) (lab j r) := by
  apply BTree.displays_triple
  · simpa [lab] using hpq
  · simp [lab,hij]
  · simp [lab,hij]

def anchorTree (n : Nat) : TargetTree n :=
  .fork (.fork (.leaf (lab (gateIndex n) 0)) (.leaf (lab (gateIndex n) 1))) (.leaf none)

theorem display_anchor {n : Nat} (T : TargetTree n) :
    T.Displays (anchorTree n) ↔ T.Trip (lab (gateIndex n) 0) (lab (gateIndex n) 1) none := by
  apply BTree.displays_triple <;> simp [lab]

/-- The explicitly indexed finite family of input subtree/probability records.
All indices are finite. Repeated records encode the same marginal equation. -/
inductive Query {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : TargetTree n → K → Prop where
  | separation (i j : Fin (3*n+1)) (hij : i ≠ j) (p q r : Fin 3) (hpq : p ≠ q) :
      Query E a (sepTree i j p q r) 1
  | anchor : Query E a (anchorTree n) 1
  | gate : Query E a (trueTree (gateIndex n)) a
  | single (v : Fin n) (c : Fin 3) : Query E a (trueTree (variableIndex v c)) (beta a)
  | gatePair (v : Fin n) (c : Fin 3) :
      Query E a (pairTree (gateIndex n) (variableIndex v c)) a
  | vertexPair (v : Fin n) (c d : Fin 3) (hcd : c ≠ d) :
      Query E a (pairTree (variableIndex v c) (variableIndex v d)) a
  | edgePair (u v : Fin n) (huv : E u v) (c : Fin 3) :
      Query E a (pairTree (variableIndex u c) (variableIndex v c)) a

def ValidTree {n : Nat} (T : TargetTree n) : Prop :=
  T.Unique ∧ ∀ x : Label (3*n+1), T.Mem x

/-- A literal finite distribution on complete rooted binary trees, satisfying
every generated exact marginal equality. -/
def IsLift {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) : Prop :=
  Probability xs ∧
  (∀ z ∈ xs, ValidTree z.2) ∧
  ∀ q p, Query E a q p → mass xs (fun T => T.Displays q) = p

def ExpectedFeasible {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : Prop :=
  ∃ xs : Atoms K (TargetTree n), IsLift E a xs

theorem lift_separated {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) (h : IsLift E a xs) :
    AlmostSure xs Separated := by
  intro z hz hw i j hij p q r hpq
  have he := h.2.2 _ _ (Query.separation i j hij p q r hpq)
  have ha := (mass_one_iff xs h.1 _).mp he z hz hw
  exact (display_sep _ i j hij p q r hpq).mp ha

theorem lift_pair_mass {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) (h : IsLift E a xs)
    (i j : Fin (3*n+1)) (hij : i ≠ j) :
    mass xs (fun T => truth T i ∧ truth T j) =
      mass xs (fun T => T.Displays (pairTree i j)) := by
  apply mass_congr_ae xs h.1.1
  intro z hz hw
  exact (display_pair _ (lift_separated E a xs h z hz hw) i j hij).symm

theorem lift_colorable {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha : a < 1)
    (xs : Atoms K (TargetTree n)) (h : IsLift E a xs) : ThreeColorable E := by
  apply gate_marginals_colorable xs h.1 E a ha
    (fun T => truth T (gateIndex n)) (fun T v c => truth T (variableIndex v c))
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [display_single] using h.2.2 _ _ Query.gate
  · intro v c
    simpa only [display_single] using h.2.2 _ _ (Query.single v c)
  · intro v c
    rw [lift_pair_mass E a xs h _ _ (Ne.symm (variable_ne_gate v c))]
    exact h.2.2 _ _ (Query.gatePair v c)
  · intro v c d hcd
    have hij : variableIndex v c ≠ variableIndex v d := by
      intro he
      exact hcd (variableIndex_injective v v c d he).2
    rw [lift_pair_mass E a xs h _ _ hij]
    exact h.2.2 _ _ (Query.vertexPair v c d hcd)
  · intro u v huv c
    have hij : variableIndex u c ≠ variableIndex v c := by
      intro he
      have huv' := (variableIndex_injective u v c c he).1
      subst v
      exact hloop u huv
    rw [lift_pair_mass E a xs h _ _ hij]
    exact h.2.2 _ _ (Query.edgePair u v huv c)

/-- Bits assigned to the tree blocks in each of the four explicit outcomes. -/
def witnessBits {n : Nat} (color : Fin n → Fin 3) (r : Fin 4)
    (i : Fin (3*n+1)) : Bool :=
  if hi : i.val = 0 then decide (gateState r)
  else
    let v : Fin n := ⟨(i.val-1)/3,by have hn := i.isLt; omega⟩
    let c : Fin 3 := ⟨(i.val-1)%3,Nat.mod_lt _ (by decide)⟩
    decide (witnessState color r v c)

@[simp] theorem witnessBits_gate {n : Nat} (color : Fin n → Fin 3) (r : Fin 4) :
    witnessBits color r (gateIndex n) = true ↔ gateState r := by
  simp [witnessBits,gateIndex]

@[simp] theorem witnessBits_variable {n : Nat} (color : Fin n → Fin 3) (r : Fin 4)
    (v : Fin n) (c : Fin 3) :
    witnessBits color r (variableIndex v c) = true ↔ witnessState color r v c := by
  have hi : (variableIndex v c).val ≠ 0 := by simp [variableIndex]
  have hv : ((variableIndex v c).val-1)/3 = v.val := by
    simp only [variableIndex]
    have hc := c.isLt
    omega
  have hc : ((variableIndex v c).val-1)%3 = c.val := by
    simp only [variableIndex]
    have hc := c.isLt
    omega
  unfold witnessBits
  rw [dite_eq_right hi]
  simp only [decide_eq_true_eq]
  have heV : (⟨((variableIndex v c).val-1)/3,by omega⟩ : Fin n) = v := Fin.ext hv
  have heC : (⟨((variableIndex v c).val-1)%3,Nat.mod_lt _ (by decide)⟩ : Fin 3) = c := Fin.ext hc
  rw [heV,heC]

def witnessTree {n : Nat} (color : Fin n → Fin 3) (r : Fin 4) : TargetTree n :=
  canonical (witnessBits color r)

def witnessLaw {n : Nat} (a : K) (color : Fin n → Fin 3) : Atoms K (TargetTree n) :=
  mapAtoms (witnessTree color) (fourAtoms a)

@[simp] theorem witness_truth_gate {n : Nat} (color : Fin n → Fin 3) (r : Fin 4) :
    truth (witnessTree color r) (gateIndex n) ↔ gateState r := by
  rw [witnessTree,canonical_truth,witnessBits_gate]

@[simp] theorem witness_truth_variable {n : Nat} (color : Fin n → Fin 3) (r : Fin 4)
    (v : Fin n) (c : Fin 3) :
    truth (witnessTree color r) (variableIndex v c) ↔ witnessState color r v c := by
  rw [witnessTree,canonical_truth,witnessBits_variable]

theorem witness_pair {n : Nat} (color : Fin n → Fin 3) (r : Fin 4)
    (i j : Fin (3*n+1)) (hij : i ≠ j) :
    (witnessTree color r).Displays (pairTree i j) ↔
      truth (witnessTree color r) i ∧ truth (witnessTree color r) j := by
  exact display_pair _ (canonical_separated _) i j hij

theorem coloring_lift {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (color : Fin n → Fin 3)
    (hc : ∀ u v, E u v → color u ≠ color v) : IsLift E a (witnessLaw a color) := by
  refine ⟨probability_map _ _ (fourAtoms_probability a ha0 ha1),?_,?_⟩
  · intro z hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    exact ⟨canonical_unique _,canonical_full _⟩
  · intro q p hq
    unfold witnessLaw
    rw [mass_map]
    cases hq with
    | separation i j hij p q r hpq =>
      calc
        _ = mass (fourAtoms a) (fun _ => True) := by
          apply mass_congr
          intro b hb
          exact ⟨fun _ => trivial,fun _ =>
            (display_sep _ i j hij p q r hpq).mpr
              (canonical_separated (witnessBits color b.2) i j hij p q r hpq)⟩
        _ = 1 := (fourAtoms_probability a ha0 ha1).2
    | anchor =>
      calc
        _ = mass (fourAtoms a) (fun _ => True) := by
          apply mass_congr
          intro b hb
          exact ⟨fun _ => trivial,fun _ => (display_anchor _).mpr
            (canonical_anchor_trip (witnessBits color b.2) (gateIndex n) 0 1 (by decide))⟩
        _ = 1 := (fourAtoms_probability a ha0 ha1).2
    | gate => simpa only [display_single,witness_truth_gate] using fourAtoms_gate a
    | single v c =>
      simpa only [display_single,witness_truth_variable] using fourAtoms_single a color v c
    | gatePair v c =>
      simpa only [witness_pair _ _ _ _ (Ne.symm (variable_ne_gate v c)),
        witness_truth_gate,witness_truth_variable] using fourAtoms_gate_pair a color v c
    | vertexPair v c d hcd =>
      have hij : variableIndex v c ≠ variableIndex v d := by
        intro he
        exact hcd (variableIndex_injective v v c d he).2
      simpa only [witness_pair _ _ _ _ hij,witness_truth_variable] using
        fourAtoms_same_vertex a color v c d hcd
    | edgePair u v huv c =>
      have hij : variableIndex u c ≠ variableIndex v c := by
        intro he
        exact hc u v huv (congrArg color (variableIndex_injective u v c c he).1)
      simpa only [witness_pair _ _ _ _ hij,witness_truth_variable] using
        fourAtoms_edge a color u v (hc u v huv) c

/-- The exact finite reduction: arbitrary candidate tree distributions are
feasible if and only if the original graph admits a proper three-coloring. -/
theorem expected_subtrees_iff_colorable {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ExpectedFeasible E a ↔ ThreeColorable E := by
  constructor
  · rintro ⟨xs,hxs⟩
    exact lift_colorable E hloop a ha1 xs hxs
  · rintro ⟨color,hcolor⟩
    exact ⟨witnessLaw a color,coloring_lift E a ha0 ha1.le color hcolor⟩

end
end ExpectedSubtrees
