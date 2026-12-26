module

public import RareLandscape.Moments

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable {l : Filter I} {ε : I → ℝ}

omit [Fintype S] [DecidableEq S] in
lemma const_inj (T : Tree X V) (a b : S) :
    ((fun _ : X => a) = (fun _ => b)) ↔ a = b :=
  ⟨fun h => congrFun h (Classical.choice (tree_leaves T)), fun h => by rw [h]⟩

omit [Fintype S] [DecidableEq S] in
lemma edge_const (T : Tree X V) (e : V × V) (he : e ∈ T.arcs) (a b c : S) :
    EdgePattern T e a b = (fun _ => c) ↔ a = c ∧ b = c := by
  classical
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := edge_leaves T e he
  constructor
  · intro h
    exact ⟨by simpa [EdgePattern,hy] using congrFun h y,
      by simpa [EdgePattern,hx] using congrFun h x⟩
  · rintro ⟨rfl,h⟩
    funext i; simp [h,EdgePattern]

variable [Fintype X] [DecidableEq X]
lemma constant_lin (T : Tree X V) (π : S → ℝ)
    (Q : V × V → Matrix S S ℝ) (z : I → Times V)
    (he : Tendsto ε l (𝓝 0)) (hb : ∀ e ∈ T.arcs, Bnd l (fun i => z i e)) (g : S) :
    Lin l ε (fun i => Law T π Q (fun e => ε i * z i e) (fun _ => g)) (π g)
      (fun i => π g * ∑ e ∈ T.arcs, z i e * Q e g g) := by
  convert atom_lin T π Q z he hb (fun _ => g) using 1
  · simp [const_inj T]
  · funext i
    rw [mul_sum]
    refine sum_congr rfl fun e he' => ?_
    simp [edge_const T e he',ite_and]
    ring

def BaseSlope (P : Truth S X V) (g : S) : ℝ :=
  P.pi g * ∑ e ∈ P.topology.arcs, P.scale e * P.generator e g g

lemma true_constant (P : Truth S X V) (he : Tendsto ε l (𝓝 0)) (g : S) :
    Lin l ε (fun i => TrueLaw P (ε i) (fun _ => g)) (P.pi g)
      (fun _ => BaseSlope P g) :=
  constant_lin P.topology P.pi P.generator (fun _ => P.scale) he
    (fun _ _ => bnd_const _ _) g

lemma fit_constant (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
    (z : I → Times V) (he : Tendsto ε l (𝓝 0))
    (hb : ∀ e ∈ T.arcs, Bnd l (fun i => z i e)) (g : S) :
    Lin l ε (fun i => FittedLaw P F T (fun e => ε i*z i e) (fun _ => g)) (P.pi g)
      (fun i => P.pi g * F.Q g g * Length T (z i)) := by
  unfold FittedLaw
  convert constant_lin T P.pi (fun _ => F.Q) z he hb g using 1
  funext i
  rw [Length, ← sum_mul]
  ring

def VariablePattern (y : Pattern X S) : Prop := ∀ g, y ≠ fun _ => g

lemma true_variable (P : Truth S X V) (he : Tendsto ε l (𝓝 0)) (y : Pattern X S)
    (hy : VariablePattern y) :
    Lin l ε (fun i => TrueLaw P (ε i) y) 0 (fun _ => Weight P y) := by
  unfold TrueLaw
  convert atom_lin P.topology P.pi P.generator (fun _ => P.scale) he
    (fun _ _ => bnd_const _ _) y using 1
  · symm; exact sum_eq_zero (fun g _ => ite_eq_right (Ne.symm (hy g)))
  · funext i
    unfold Weight
    refine sum_congr rfl fun e _ => sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
    by_cases hg : g = h
    · subst h
      have h₁ : EdgePattern P.topology e g g ≠ y := by
        rw [show EdgePattern P.topology e g g = fun _ => g by funext j; simp [EdgePattern]]
        exact Ne.symm (hy g)
      simp [h₁]
    simp [hg]

omit [Fintype V] [DecidableEq X] in
lemma weight_nonneg (P : Truth S X V) (y : Pattern X S) : 0 ≤ Weight P y := by
  classical
  refine sum_nonneg fun e he => sum_nonneg fun g _ => sum_nonneg fun h _ => ?_
  split
  · next hh =>
      exact mul_nonneg (mul_pos (P.scales_pos e he) (P.positive g)).le
        ((P.rate e he).1 g h hh.1)
  exact le_rfl

lemma single_variable (P : Truth S X V) (y : Pattern X S) (hy : y ∈ SinglePatterns P) :
    VariablePattern y := by
  obtain ⟨e,he,g,h,hg,rfl⟩ := weight_edge P y hy
  intro i h
  obtain ⟨hu,hv⟩ := (edge_const _ e he _ _ _).mp h
  exact hg (hu.trans hv.symm)

end RareLandscapeProof
