import ExpectedSubtrees.Probability

set_option linter.unusedSectionVars false

namespace ExpectedSubtrees

variable {K Ω V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A graph is supplied by its adjacency relation. The application uses a finite
simple undirected graph, but the reduction itself needs neither symmetry nor
irreflexivity as assumptions. -/
def ThreeColorable (E : V → V → Prop) : Prop :=
  ∃ color : V → Fin 3, ∀ u v, E u v → color u ≠ color v

/-- The second nontrivial prescribed confidence. -/
def beta (a : K) : K := a + (1 - a) / 3

/-- High-confidence Boolean moments used by the reduction. -/
def GateMarginals (xs : Atoms K Ω) (E : V → V → Prop) (a : K)
    (G : Ω → Prop) (X : Ω → V → Fin 3 → Prop) : Prop :=
  mass xs G = a ∧
  (∀ v c, mass xs (fun x => X x v c) = beta a) ∧
  (∀ v c, mass xs (fun x => G x ∧ X x v c) = a) ∧
  (∀ v c d, c ≠ d → mass xs (fun x => X x v c ∧ X x v d) = a) ∧
  (∀ u v, E u v → ∀ c, mass xs (fun x => X x u c ∧ X x v c) = a)

theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  by_cases h0 : c = 0
  · exact Or.inl h0
  by_cases h1 : c = 1
  · exact Or.inr (Or.inl h1)
  right; right
  apply Fin.ext
  have hn0 : c.val ≠ 0 := by intro h; exact h0 (Fin.ext h)
  have hn1 : c.val ≠ 1 := by intro h; exact h1 (Fin.ext h)
  omega

theorem gate_marginals_colorable (xs : Atoms K Ω) (hp : Probability xs)
    (E : V → V → Prop) (a : K) (ha : a < 1)
    (G : Ω → Prop) (X : Ω → V → Fin 3 → Prop)
    (hm : GateMarginals xs E a G X) : ThreeColorable E := by
  rcases hm with ⟨hG,hX,hGX,hVV,hE⟩
  have hinc (v : V) (c : Fin 3) : AlmostSure xs (fun x => G x → X x v c) := by
    apply event_inclusion_of_equal_mass xs hp.1 G (fun x => X x v c)
    rw [hGX, hG]
  let Y : Ω → V → Fin 3 → Prop := fun x v c => X x v c ∧ ¬ G x
  have hY (v : V) (c : Fin 3) : mass xs (fun x => Y x v c) = (1-a)/3 := by
    change mass xs (fun x => X x v c ∧ ¬ G x) = _
    rw [mass_sub_event xs hp.1 (fun x => X x v c) G (hinc v c), hX, hG]
    simp [beta]
  have hpair (u v : V) (c d : Fin 3)
      (h : mass xs (fun x => X x u c ∧ X x v d) = a) :
      AlmostSure xs (fun x => ¬ (Y x u c ∧ Y x v d)) := by
    apply (mass_zero_iff xs hp.1 _).mp
    calc
      mass xs (fun x => Y x u c ∧ Y x v d) =
          mass xs (fun x => (X x u c ∧ X x v d) ∧ ¬ G x) := by
        apply mass_congr
        intro b hb
        simp only [Y]
        tauto
      _ = mass xs (fun x => X x u c ∧ X x v d) - mass xs G := by
        apply mass_sub_event xs hp.1
        intro b hb hw hg
        exact ⟨hinc u c b hb hw hg, hinc v d b hb hw hg⟩
      _ = 0 := by rw [h,hG,sub_self]
  have hYV (v : V) (c d : Fin 3) (h : c ≠ d) := hpair v v c d (hVV v c d h)
  have hYE (u v : V) (h : E u v) (c : Fin 3) := hpair u v c c (hE u v h c)
  have hcover (v : V) : AlmostSure xs (fun x => ¬ G x → ∃ c, Y x v c) := by
    let P : Ω → Prop := fun x => Y x v 0 ∨ Y x v 1 ∨ Y x v 2
    have hz01 : mass xs (fun x => Y x v 0 ∧ Y x v 1) = 0 :=
      (mass_zero_iff xs hp.1 _).mpr (hYV v 0 1 (by decide))
    have hz012 : mass xs (fun x => Y x v 0 ∧ (Y x v 1 ∨ Y x v 2)) = 0 := by
      apply (mass_zero_iff xs hp.1 _).mpr
      intro b hb hw hy
      rcases hy.2 with hy1 | hy2
      · exact hYV v 0 1 (by decide) b hb hw ⟨hy.1,hy1⟩
      · exact hYV v 0 2 (by decide) b hb hw ⟨hy.1,hy2⟩
    have hz12 : mass xs (fun x => Y x v 1 ∧ Y x v 2) = 0 :=
      (mass_zero_iff xs hp.1 _).mpr (hYV v 1 2 (by decide))
    have hP : mass xs P = 1 - a := by
      dsimp [P]
      rw [mass_union, mass_union, hz012, hz12, hY, hY, hY]
      have h3 : (3 : K) ≠ 0 := by norm_num
      have hd := div_mul_cancel₀ (1-a) h3
      linarith
    have hGc : mass xs (fun x => ¬ G x) = 1 - a := by
      rw [mass_compl, hp.2, hG]
    have he : mass xs (fun x => ¬ G x ∧ P x) = mass xs (fun x => ¬ G x) := by
      calc
        mass xs (fun x => ¬ G x ∧ P x) = mass xs P := by
          apply mass_congr
          intro b hb
          dsimp [P,Y]
          tauto
        _ = _ := hP.trans hGc.symm
    have hi := event_inclusion_of_equal_mass xs hp.1 (fun x => ¬ G x) P he
    intro b hb hw hg
    rcases hi b hb hw hg with h0 | h1 | h2
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
    · exact ⟨2,h2⟩
  have hpos : 0 < mass xs (fun x => ¬ G x) := by
    rw [mass_compl,hp.2,hG]
    exact sub_pos.mpr ha
  obtain ⟨b,hb,hw,hg⟩ := exists_positive_event xs hp.1 (fun x => ¬ G x) hpos
  have hc (v : V) : ∃ c, Y b.2 v c := hcover v b hb hw hg
  let color : V → Fin 3 := fun v => Classical.choose (hc v)
  have hcolor (v : V) : Y b.2 v (color v) := Classical.choose_spec (hc v)
  refine ⟨color,?_⟩
  intro u v huv he
  exact hYE u v huv (color u) b hb hw ⟨hcolor u, he ▸ hcolor v⟩

def gateState (r : Fin 4) : Prop := r = 0

/-- The all-ones outcome followed by the three cyclic colorings. -/
def fourAtoms (a : K) : Atoms K (Fin 4) :=
  [(a,⟨0,by decide⟩),((1-a)/3,⟨1,by decide⟩),((1-a)/3,⟨2,by decide⟩),((1-a)/3,⟨3,by decide⟩)]

def witnessState (color : V → Fin 3) (r : Fin 4) (v : V) (c : Fin 3) : Prop :=
  r = 0 ∨ c.val = ((color v).val + r.val - 1) % 3

theorem fourAtoms_probability (a : K) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Probability (fourAtoms a) := by
  constructor
  · intro p hp
    simp only [fourAtoms,List.mem_cons,List.not_mem_nil,or_false] at hp
    have hd : 0 ≤ (1-a)/3 := div_nonneg (sub_nonneg.mpr ha1) (by norm_num)
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · simp only [fourAtoms,mass,ite_true]
    have h3 : (3 : K) ≠ 0 := by norm_num
    have hd := div_mul_cancel₀ (1-a) h3
    linarith

theorem fourAtoms_gate (a : K) : mass (fourAtoms a) gateState = a := by
  simp [fourAtoms,mass,gateState]

theorem fourAtoms_single (a : K) (color : V → Fin 3) (v : V) (c : Fin 3) :
    mass (fourAtoms a) (fun r => witnessState color r v c) = beta a := by
  have hf3 : ((3 : Fin 4) : Nat) = 3 := rfl
  rcases fin3_cases (color v) with h | h | h <;>
  rcases fin3_cases c with rfl | rfl | rfl <;>
  norm_num [fourAtoms,mass,witnessState,beta,h,hf3,Fin.val_ofNat]

theorem fourAtoms_gate_pair (a : K) (color : V → Fin 3) (v : V) (c : Fin 3) :
    mass (fourAtoms a) (fun r => gateState r ∧ witnessState color r v c) = a := by
  simp [fourAtoms,mass,gateState,witnessState]

theorem fourAtoms_same_vertex (a : K) (color : V → Fin 3) (v : V)
    (c d : Fin 3) (hcd : c ≠ d) :
    mass (fourAtoms a) (fun r => witnessState color r v c ∧ witnessState color r v d) = a := by
  calc
    _ = mass (fourAtoms a) gateState := by
      apply mass_congr
      intro b hb
      change (_ ∧ _) ↔ b.2 = 0
      constructor
      · rintro ⟨hc,hd⟩
        rcases hc with hc | hc
        · exact hc
        rcases hd with hd | hd
        · exact hd
        exact False.elim (hcd (Fin.ext (hc.trans hd.symm)))
      · intro h
        exact ⟨Or.inl h,Or.inl h⟩
    _ = a := fourAtoms_gate a

theorem fourAtoms_edge (a : K) (color : V → Fin 3) (u v : V)
    (huv : color u ≠ color v) (c : Fin 3) :
    mass (fourAtoms a) (fun r => witnessState color r u c ∧ witnessState color r v c) = a := by
  calc
    _ = mass (fourAtoms a) gateState := by
      apply mass_congr
      intro b hb
      change (_ ∧ _) ↔ b.2 = 0
      constructor
      · rintro ⟨hc,hd⟩
        rcases hc with hc | hc
        · exact hc
        rcases hd with hd | hd
        · exact hd
        by_cases hz : b.2 = 0
        · exact hz
        have hr : b.2.val ≠ 0 := by intro h; exact hz (Fin.ext h)
        have hcu := (color u).isLt
        have hcv := (color v).isLt
        have hrb := b.2.isLt
        have hval : (color u).val = (color v).val := by omega
        exact False.elim (huv (Fin.ext hval))
      · intro h
        exact ⟨Or.inl h,Or.inl h⟩
    _ = a := fourAtoms_gate a

theorem coloring_gate_marginals (E : V → V → Prop) (a : K)
    (color : V → Fin 3) (hc : ∀ u v, E u v → color u ≠ color v) :
    GateMarginals (fourAtoms a) E a gateState (witnessState color) := by
  refine ⟨fourAtoms_gate a, fourAtoms_single a color, fourAtoms_gate_pair a color,
    fourAtoms_same_vertex a color, ?_⟩
  intro u v huv c
  exact fourAtoms_edge a color u v (hc u v huv) c

end
end ExpectedSubtrees
