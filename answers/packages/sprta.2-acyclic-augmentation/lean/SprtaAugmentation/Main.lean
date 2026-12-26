import SprtaAugmentation.Defs

/-!
The proofs below establish the actual closed-walk correspondence. In particular,
neither the interaction criterion nor the port reduction occurs as a hypothesis.
-/

namespace SprtaAugmentation

universe u v

namespace Walk

variable {V : Type u} {R S : V → V → Prop} {x y z : V}

theorem single (h : R x y) : Walk R x y := .cons h (.nil y)

theorem append (h : Walk R x y) (k : Walk R y z) : Walk R x z := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h (ih k)

theorem mono (hRS : ∀ a b, R a b → S a b) (h : Walk R x y) : Walk S x y := by
  induction h with
  | nil a => exact .nil a
  | cons h _ ih => exact .cons (hRS _ _ h) ih

end Walk

theorem acyclic_mono {V : Type u} {R S : V → V → Prop}
    (hR : Acyclic R) (hSR : ∀ x y, S x y → R x y) : Acyclic S := by
  intro x y hxy hyx
  exact hR (hSR _ _ hxy) (hyx.mono hSR)

/-- Along a walk, any phase function that never decreases on edges also never
    decreases between the endpoints. -/
theorem walk_phase_mono {V : Type u} {R : V → V → Prop} (phase : V → ℕ)
    (hmono : ∀ x y, R x y → phase x ≤ phase y)
    {x y : V} (h : Walk R x y) : phase x ≤ phase y := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact (hmono _ _ h).trans ih

theorem walk_same_phase {V : Type u} {R : V → V → Prop} (phase : V → ℕ)
    (hmono : ∀ x y, R x y → phase x ≤ phase y) (k : ℕ) :
    ∀ {x y : V}, Walk R x y → phase x = k → phase y = k →
      Walk (fun a b => R a b ∧ phase a = k ∧ phase b = k) x y := by
  intro x y h
  induction h with
  | nil x => intro _ _; exact .nil x
  | @cons x y z hxy hyz ih =>
      intro hx hz
      have hleft := hmono x y hxy
      have hright := walk_phase_mono phase hmono hyz
      have hy : phase y = k := by omega
      exact .cons ⟨hxy, hx, hy⟩ (ih hy hz)

/-- A formal no-return scaffold lemma. The intended phases are the upper
    backbone (0), attachment-port chains (1), and terminal leaves (2). -/
theorem acyclic_of_acyclic_phases {V : Type u} {R : V → V → Prop}
    (phase : V → ℕ) (hmono : ∀ x y, R x y → phase x ≤ phase y)
    (hwithin : ∀ k : ℕ, Acyclic (fun a b => R a b ∧ phase a = k ∧ phase b = k)) :
    Acyclic R := by
  intro x y hxy hyx
  have hleft := hmono x y hxy
  have hright := walk_phase_mono phase hmono hyx
  have hy : phase y = phase x := by omega
  exact hwithin (phase x) ⟨hxy, rfl, hy⟩
    (walk_same_phase phase hmono (phase x) hyx hy rfl)

section General

variable {V : Type u} {E : Type v}
variable (base : V → V → Prop) (chosen : E → Prop) (tail head : E → V)

theorem base_walk_lifts {x y : V} (h : Walk base x y) :
    Walk (Augmented base chosen tail head) x y :=
  h.mono (fun _ _ hxy => Or.inl hxy)

theorem interaction_walk_lifts {e f : E}
    (h : Walk (Interaction base chosen tail head) e f) :
    Walk (Augmented base chosen tail head) (tail e) (tail f) := by
  induction h with
  | nil e => exact .nil (tail e)
  | @cons e f g hef _ ih =>
      rcases hef with ⟨he, _, hbetween⟩
      exact .cons (Or.inr ⟨e, he, rfl, rfl⟩)
        ((base_walk_lifts base chosen tail head hbetween).append ih)

/-- Either no proposal is used, or a walk has a first and last proposal,
    with only backbone steps before and after an interaction-graph walk. -/
theorem walk_decomposition {x y : V}
    (h : Walk (Augmented base chosen tail head) x y) :
    Walk base x y ∨
      ∃ e f, chosen e ∧ chosen f ∧ Walk base x (tail e) ∧
        Walk (Interaction base chosen tail head) e f ∧ Walk base (head f) y := by
  induction h with
  | nil x => exact Or.inl (.nil x)
  | @cons x y z hxy _ ih =>
      rcases hxy with hb | ⟨e, he, rfl, rfl⟩
      · rcases ih with hbase | ⟨e, f, he, hf, hp, hm, hs⟩
        · exact Or.inl (.cons hb hbase)
        · exact Or.inr ⟨e, f, he, hf, .cons hb hp, hm, hs⟩
      · rcases ih with hbase | ⟨f, g, hf, hg, hp, hm, hs⟩
        · exact Or.inr ⟨e, e, he, he, .nil _, .nil _, hbase⟩
        · exact Or.inr ⟨e, g, he, hg, .nil _, .cons ⟨he, hf, hp⟩ hm, hs⟩

/-- The paper's main compatibility theorem, for arbitrary acyclic backbones.
    It includes reflexive backbone reachability and therefore also self-loops. -/
theorem interaction_criterion (hb : Acyclic base) :
    Acyclic (Augmented base chosen tail head) ↔
      Acyclic (Interaction base chosen tail head) := by
  constructor
  · intro haug e f hef hfe
    rcases hef with ⟨he, _, hbetween⟩
    apply haug (Or.inr ⟨e, he, rfl, rfl⟩)
    exact (base_walk_lifts base chosen tail head hbetween).append
      (interaction_walk_lifts base chosen tail head hfe)
  · intro hi x y hxy hyx
    rcases hxy with hbase | ⟨e, he, rfl, rfl⟩
    · rcases walk_decomposition base chosen tail head hyx with
        hback | ⟨e, f, he, hf, hp, hm, hs⟩
      · exact hb hbase hback
      · exact hi ⟨hf, he, hs.append (.cons hbase hp)⟩ hm
    · rcases walk_decomposition base chosen tail head hyx with
        hback | ⟨f, g, hf, hg, hp, hm, hs⟩
      · exact hi ⟨he, he, hback⟩ (.nil e)
      · exact hi ⟨he, hf, hp⟩ (hm.append (.single ⟨hg, he, hs⟩))

end General

theorem walk_empty_iff {V : Type u} {x y : V} :
    Walk (fun (_ _ : V) => False) x y ↔ x = y := by
  constructor
  · intro h
    cases h with
    | nil => rfl
    | cons h _ => exact False.elim h
  · rintro rfl
    exact .nil _

theorem line_graph_criterion {I : Type u} {E : Type v}
    (chosen : E → Prop) (source target : E → I) :
    Acyclic (Proposal chosen source target) ↔
      Acyclic (LineGraph chosen source target) := by
  have hempty : Acyclic (fun (_ _ : I) => False) := by
    intro x y h
    exact False.elim h
  have h := interaction_criterion (fun (_ _ : I) => False) chosen source target hempty
  have base : Augmented (fun (_ _ : I) => False) chosen source target =
      Proposal chosen source target := by
    funext i j
    simp [Augmented]
  have edges : Interaction (fun (_ _ : I) => False) chosen source target =
      LineGraph chosen source target := by
    funext e f
    simp [Interaction, LineGraph, walk_empty_iff]
  rwa [base, edges] at h

section Ports

variable {I : Type u}

theorem chain_walk_coordinates {bound : ℕ} {x y : I × ℕ}
    (h : Walk (Chain bound) x y) : x.1 = y.1 ∧ x.2 ≤ y.2 := by
  induction h with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons h _ ih =>
      rcases h with ⟨hmodule, hstep, _⟩
      exact ⟨hmodule.trans ih.1, by omega⟩

theorem chain_walk_exists (bound : ℕ) (i : I) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ bound) : Walk (Chain bound) (i, a) (i, b) := by
  have hsteps : ∀ d : ℕ, a + d ≤ bound → Walk (Chain bound) (i, a) (i, a + d) := by
    intro d
    induction d with
    | zero => intro _; simpa using (Walk.nil (i, a) : Walk (Chain bound) (i, a) (i, a))
    | succ d ih =>
        intro hbound
        have hprev : a + d ≤ bound := by omega
        apply (ih hprev).append
        exact .single ⟨rfl, by omega, hbound⟩
  have heq : a + (b - a) = b := by omega
  simpa only [heq] using hsteps (b - a) (by omega)

theorem chain_acyclic (bound : ℕ) : Acyclic (Chain (I := I) bound) := by
  intro x y hxy hyx
  have hback := chain_walk_coordinates hyx
  rcases hxy with ⟨_, hstep, _⟩
  omega

variable {m : ℕ} (source target : Fin m → I) (chosen : Fin m → Prop)

theorem port_backbone_reachability (e f : Fin m) :
    Walk (Chain (2 * m)) (portHead target e) (portTail source f) ↔
      target e = source f := by
  constructor
  · intro h
    exact (chain_walk_coordinates h).1
  · intro hmodule
    unfold portHead portTail
    rw [hmodule]
    exact chain_walk_exists (2 * m) (source f) e.val (m + 1 + f.val)
      (by have he := e.isLt; omega) (by have hf := f.isLt; omega)

theorem port_interaction_eq :
    Interaction (Chain (2 * m)) chosen (portTail source) (portHead target) =
      LineGraph chosen source target := by
  funext e f
  apply propext
  simp only [Interaction, LineGraph, port_backbone_reachability]

/-- Every selected subset preserves exactly the cycles of the input digraph. -/
theorem port_reduction :
    Acyclic (Augmented (Chain (2 * m)) chosen (portTail source) (portHead target)) ↔
      Acyclic (Proposal chosen source target) := by
  rw [interaction_criterion (Chain (2 * m)) chosen (portTail source) (portHead target)
      (chain_acyclic (2 * m))]
  rw [port_interaction_eq source target chosen]
  exact (line_graph_criterion chosen source target).symm

theorem port_heads_injective : Function.Injective (portHead target) := by
  intro e f h
  apply Fin.ext
  exact congrArg Prod.snd h

theorem port_tails_injective : Function.Injective (portTail source) := by
  intro e f h
  apply Fin.ext
  have hp := congrArg Prod.snd h
  change m + 1 + e.val = m + 1 + f.val at hp
  omega

theorem port_head_ne_tail (e f : Fin m) : portHead target e ≠ portTail source f := by
  intro h
  have hp := congrArg Prod.snd h
  change e.val = m + 1 + f.val at hp
  have he := e.isLt
  omega

/-- With freely ordered pendant attachment points, put all outgoing ports before
    all incoming ports. No incoming port can reach any outgoing port, so every
    proposed arc can be retained. This is the complementary positive theorem. -/
theorem free_pendant_ports_acyclic :
    Acyclic (Augmented (Chain (2 * m)) chosen (portHead source) (portTail target)) := by
  apply (interaction_criterion (Chain (2 * m)) chosen (portHead source) (portTail target)
    (chain_acyclic (2 * m))).mpr
  intro e f hef _
  have hpositions := (chain_walk_coordinates hef.2.2).2
  change m + 1 + e.val ≤ f.val at hpositions
  have hf := f.isLt
  omega

/-- This is the weight-preserving many-one reduction. The standard NP-hardness
    of maximum acyclic subgraph is cited in the paper, not postulated in Lean. -/
theorem weighted_threshold_reduction (available : Finset (Fin m))
    (w : Fin m → ℚ) (threshold : ℚ) :
    (∃ F : Finset (Fin m), F ⊆ available ∧
      Acyclic (Augmented (Chain (2 * m)) (fun e => e ∈ F)
        (portTail source) (portHead target)) ∧ threshold ≤ retainedWeight w F) ↔
    (∃ F : Finset (Fin m), F ⊆ available ∧
      Acyclic (Proposal (fun e => e ∈ F) source target) ∧
        threshold ≤ retainedWeight w F) := by
  constructor
  · rintro ⟨F, hsub, hacyclic, hweight⟩
    exact ⟨F, hsub, (port_reduction source target (fun e => e ∈ F)).mp hacyclic, hweight⟩
  · rintro ⟨F, hsub, hacyclic, hweight⟩
    exact ⟨F, hsub, (port_reduction source target (fun e => e ∈ F)).mpr hacyclic, hweight⟩

end Ports

end SprtaAugmentation
