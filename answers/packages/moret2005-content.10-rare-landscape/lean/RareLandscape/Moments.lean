module

public import RareLandscape.Linear
public import RareLandscape.Tree

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]

lemma collapse {A B : Type*} [Fintype A] [Fintype B] (p : A → Prop) [DecidablePred p]
    (k : A → B) (f : A → ℝ) (g : B → ℝ) (hk : ∀ b, ∃! a, p a ∧ k a = b)
    (hf : ∀ a, p a → f a = g (k a)) :
    ∑ a, f a * (if p a then 1 else 0) = ∑ b, g b := by
  classical
  calc
    _ = ∑ a, ∑ b, if p a ∧ k a = b then f a else 0 := by
      refine sum_congr rfl fun a _ => ?_
      by_cases h : p a <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      obtain ⟨a,ha,h⟩ := hk b
      rw [Fintype.sum_eq_single a (fun i hi => ite_eq_right (fun h' => hi (h _ h'))),
        ite_eq_left ha,hf a ha.1,ha.2]

attribute [-instance] Fintype.decidableForallFintype in
lemma nojump (T : Tree X V) (π : S → ℝ) (u : Pattern X S → ℝ) :
    (∑ η : V → S, (u (fun x => η (T.leaf x)) * π (η T.root)) *
      ∏ e ∈ T.arcs, (if η e.1 = η e.2 then 1 else 0)) = ∑ g, u (fun _ => g) * π g := by
  simp_rw [prod_boole]
  refine collapse (fun η : V → S => ∀ i ∈ T.arcs, η i.1 = η i.2) (fun η => η T.root) _ _ ?_ ?_
  · intro g
    refine ⟨fun _ => g, ⟨fun _ _ => rfl, rfl⟩, fun η h => ?_⟩
    exact funext fun v => (tree_flat T η h.1 v).trans h.2
  · intro η h
    have hx : (fun x => η (T.leaf x)) = fun _ => η T.root := funext fun _ => tree_flat T η h _
    rw [hx]

attribute [-instance] Fintype.decidableForallFintype in
lemma onejump (T : Tree X V) (e : V × V) (he : e ∈ T.arcs)
    (π : S → ℝ) (A : Matrix S S ℝ) (z : ℝ) (u : Pattern X S → ℝ) :
    (∑ η : V → S, (u (fun x => η (T.leaf x)) * π (η T.root)) *
      (z * A (η e.1) (η e.2) * ∏ f ∈ T.arcs.erase e, if η f.1 = η f.2 then 1 else 0)) =
    ∑ g, ∑ h, z * π g * A g h * u (EdgePattern T e g h) := by
  simp_rw [prod_boole, ← mul_assoc]
  rw [← Fintype.sum_prod_type']
  refine collapse (fun η : V → S => ∀ i ∈ T.arcs.erase e, η i.1 = η i.2)
    (fun η => (η e.1, η e.2)) _ _ ?_ ?_
  · rintro ⟨g,h⟩
    obtain ⟨η,hη,hu⟩ := edge_unique T e he g h
    refine ⟨η, ⟨hη.2.2.2,Prod.ext hη.2.1 hη.2.2.1⟩, fun σ hh => ?_⟩
    have eg : σ e.1 = g := congrArg Prod.fst hh.2
    exact hu σ ⟨(edge_pattern T e he σ hh.1).1.trans eg, eg,
      congrArg Prod.snd hh.2, hh.1⟩
  · intro η h
    obtain ⟨hr,hx⟩ := edge_pattern T e he η h
    have hy : (fun x => η (T.leaf x)) = EdgePattern T e (η e.1) (η e.2) := funext hx
    rw [hy,hr]
    ring

variable [Fintype X] [DecidableEq X]
lemma law_aggregate (T : Tree X V) (π : S → ℝ) (Q : V × V → Matrix S S ℝ)
    (t : Times V) (u : Pattern X S → ℝ) :
    ∑ y, Law T π Q t y * u y =
    ∑ η : V → S, (u (fun x => η (T.leaf x)) * π (η T.root)) *
      ∏ e ∈ T.arcs, Transition (Q e) (t e) (η e.1) (η e.2) := by
  classical
  simp only [Law, sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun η _ => ?_
  rw [Fintype.sum_eq_single (fun x => η (T.leaf x))]
  · rw [ite_eq_left (show LeafMatch T (fun x => η (T.leaf x)) η from fun _ => rfl)]
    ring
  · exact fun y hy => ite_eq_right fun h => hy (funext h).symm

lemma law_lin {l : Filter I} {ε : I → ℝ} (T : Tree X V) (π : S → ℝ)
    (Q : V × V → Matrix S S ℝ) (z : I → Times V)
    (he : Tendsto ε l (𝓝 0)) (hb : ∀ e ∈ T.arcs, Bnd l (fun i => z i e))
    (u : Pattern X S → ℝ) :
    Lin l ε (fun i => ∑ y, Law T π Q (fun e => ε i * z i e) y * u y)
      (∑ g, u (fun _ => g) * π g)
      (fun i => ∑ e ∈ T.arcs, ∑ g, ∑ h, z i e * π g * Q e g h * u (EdgePattern T e g h)) := by
  have hp (η : V → S) := (lin_prod T.arcs
    (fun e i => Transition (Q e) (ε i * z i e) (η e.1) (η e.2))
    (fun e => if η e.1 = η e.2 then 1 else 0)
    (fun e i => z i e * Q e (η e.1) (η e.2)) he
    (fun e h => transition_lin _ _ _ he (hb e h))).scale (u (fun x => η (T.leaf x)) * π (η T.root))
  have hh := lin_sum univ _ _ _ (fun η _ => hp η)
  simp_rw [law_aggregate, ← nojump T π u]
  convert hh using 1
  funext i
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e he' => (onejump T e he' π (Q e) (z i e) u).symm

lemma atom_lin {l : Filter I} {ε : I → ℝ} (T : Tree X V) (π : S → ℝ)
    (Q : V × V → Matrix S S ℝ) (z : I → Times V)
    (he : Tendsto ε l (𝓝 0)) (hb : ∀ e ∈ T.arcs, Bnd l (fun i => z i e))
    (y : Pattern X S) :
    Lin l ε (fun i => Law T π Q (fun e => ε i * z i e) y)
      (∑ g, if (fun _ => g) = y then π g else 0)
      (fun i => ∑ e ∈ T.arcs, ∑ g, ∑ h, if EdgePattern T e g h = y
        then z i e * π g * Q e g h else 0) := by
  simpa [mul_ite, ite_mul] using law_lin T π Q z he hb (fun w => if w = y then 1 else 0)

end RareLandscapeProof
