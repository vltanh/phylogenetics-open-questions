module

public import TreeHMMSpacers.Defs

public section

open scoped BigOperators

namespace TreeHMMSpacers

/-- Empty spacers remain empty when the insertion rate vanishes. -/
theorem noSpacerBirths
    {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (t : ℝ) (y : Word A)
    (hb : p.birth = 0) (_hd : 0 < p.death) (_ht : 0 ≤ t) :
    edge p t [] y = if y = [] then 1 else 0 := by
  have hr : rho p = 0 := by simp [rho, hb]
  cases y with
  | nil => simp [edge, mortalConvolution, immortalBlock, hr, letterMass]
  | cons a tail =>
    rw [ite_eq_right (List.cons_ne_nil _ _)]
    unfold edge
    apply Finset.sum_eq_zero
    intro j hj
    by_cases h : j = 0
    · subst j
      simp [mortalConvolution]
    · simp [immortalBlock, hr, h]

private abbrev zeroConfiguration {A C : Type} (w : Word A) : Configuration A C :=
  ⟨0, Fin.elim0, ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun _ => w⟩⟩

private theorem zeroConfiguration_injective {A C : Type} :
    Function.Injective (zeroConfiguration (A := A) (C := C)) := by
  intro x y h
  exact congrArg (fun (z : Configuration A C) => z.2.2.spacer 0) h

private theorem zeroConfiguration_range {A C : Type} (y : Configuration A C)
    (hy : y.1 = 0) : y ∈ Set.range (zeroConfiguration (A := A) (C := C)) := by
  rcases y with ⟨n, cs, ⟨m, d, r, s⟩⟩
  change n = 0 at hy
  subst n
  have hcs : cs = Fin.elim0 := funext fun i => i.elim0
  have hm : m = Fin.elim0 := funext fun i => i.elim0
  have hd : d = Fin.elim0 := funext fun i => i.elim0
  have hr : r = Fin.elim0 := funext fun i => i.elim0
  have hs : s = fun _ => s 0 := funext fun i => congrArg s (Fin.eq_zero i)
  exact ⟨s 0, by
    simp only [hcs, hm, hd, hr, zeroConfiguration]
    exact congrArg (fun f : Fin (0 + 1) → Word A =>
      (⟨0, Fin.elim0, ⟨Fin.elim0, Fin.elim0, Fin.elim0, f⟩⟩ : Configuration A C)) hs.symm⟩

private theorem readout_zeroConfiguration {A C : Type} (w : Word A) :
    readout (zeroConfiguration (C := C) w) = w := by
  simp [readout, taggedReadout, zeroConfiguration, taggedRoute, tagSpacer, List.map_map,
    Function.comp_def]

private theorem step_zeroConfiguration {A C : Type} [Fintype A] [DecidableEq A] [DecidableEq C]
    (m : Model A C) (s : ℝ) (x y : Word A) :
    configurationStep m s (zeroConfiguration x) (zeroConfiguration y) = edge m.leading s x y := by
  simp only [zeroConfiguration, configurationStep, ite_true, frameStep]
  rw [Fin.prod_univ_zero, one_mul, Fin.prod_univ_one]
  rfl

private theorem subtree_zeroConfiguration {A C : Type}
    [Fintype A] [DecidableEq A] [DecidableEq C] {k : ℕ}
    (m : Model A C) (w : LeafWords A k) (t : Tree k) (x : Word A) :
    subtreeMass (configurationStep m) readout w t (zeroConfiguration x) =
      subtreeMass (edge m.leading) id w t x := by
  induction t generalizing x with
  | leaf i => simp [subtreeMass, readout_zeroConfiguration]
  | branch d l e r hl hr =>
    have hsum (s : ℝ) (u : Tree k) (hu : ∀ y, subtreeMass (configurationStep m)
        readout w u (zeroConfiguration y) = subtreeMass (edge m.leading) id w u y) :
        (∑' y, configurationStep m s (zeroConfiguration x) y *
            subtreeMass (configurationStep m) readout w u y) =
          ∑' y, edge m.leading s x y * subtreeMass (edge m.leading) id w u y := by
      have hsupport : Function.support (fun y =>
          configurationStep m s (zeroConfiguration x) y *
            subtreeMass (configurationStep m) readout w u y) ⊆ Set.range zeroConfiguration := by
        intro y hy
        apply zeroConfiguration_range
        by_contra h
        apply Function.mem_support.mp hy
        simp [configurationStep, h]
      rw [← zeroConfiguration_injective.tsum_eq hsupport]
      exact tsum_congr fun y => by rw [step_zeroConfiguration, hu]
    simp only [subtreeMass]
    rw [hsum d l hl, hsum e r hr]

/-- A zero-length scaffold gives the joint leaf law of its leading spacer. -/
theorem zeroScaffold
    {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    {k : ℕ} (m : Model A C) (t : Tree k)
    (_hm : m.Valid) (_ht : t.Valid) (hzero : m.length = LengthPrior.fixed 0)
    (w : LeafWords A k) :
    augmentedLeafMass m t readout w = spacerOnlyLeafMass m.leading t w := by
  unfold augmentedLeafMass spacerOnlyLeafMass
  have hsupport : Function.support (fun y =>
      configurationStationary m y * subtreeMass (configurationStep m) readout w t y) ⊆
      Set.range zeroConfiguration := by
    intro y hy
    apply zeroConfiguration_range
    by_contra h
    apply Function.mem_support.mp hy
    simp [configurationStationary, hzero, LengthPrior.mass, Ne.symm h]
  rw [← zeroConfiguration_injective.tsum_eq hsupport]
  apply tsum_congr
  intro x
  rw [subtree_zeroConfiguration]
  simp only [configurationStationary, zeroConfiguration, hzero, LengthPrior.mass, ite_true,
    List.ofFn_zero, classMass, one_mul, frameStationary]
  rw [Fin.prod_univ_zero, one_mul, Fin.prod_univ_one]
  rfl

end TreeHMMSpacers
