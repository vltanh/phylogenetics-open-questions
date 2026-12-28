module

public import QuotientMeasure
public import GridDefect
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

namespace LengthPriors

open MeasureTheory Finset

section Continuous
variable {E : Type*} [Fintype E] [DecidableEq E]

theorem coordinate_tie_null {u v : E} (h : u ≠ v) :
    (volume : Measure (E → ℝ)) {x | x u = x v} = 0 := by
  let S : Submodule ℝ (E → ℝ) :=
    { carrier := {x | x u = x v}
      zero_mem' := rfl
      add_mem' := fun {x y} hx hy => by change x u + y u = x v + y v; rw [hx, hy]
      smul_mem' := fun c x hx => by change c * x u = c * x v; rw [hx] }
  apply Measure.addHaar_submodule volume S
  intro eq
  have w : (fun i : E => if i = u then (1:ℝ) else 0) ∈ S := eq ▸ Submodule.mem_top
  change (if u = u then (1:ℝ) else 0) = (if v = u then 1 else 0) at w
  simp [h.symm] at w

theorem ae_injective_lengths (μ : Measure (E → ℝ)) (ac : μ ≪ volume) :
    ∀ᵐ x ∂μ, Function.Injective x := by
  suffices ∀ᵐ x ∂μ, ∀ u v : E, u ≠ v → x u ≠ x v by
    filter_upwards [this] with x hx
    exact fun u v he => by_contra fun h => hx u v h he
  apply (ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => ?_)
  by_cases h : u = v
  · exact Filter.Eventually.of_forall fun _ hn => (hn h).elim
  · have hnull := ac (coordinate_tie_null h)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    exact fun _ => hx

/-- On a faithful coordinate-permutation chart, absolutely continuous lengths
    have trivial stabilizer almost everywhere. -/
theorem ae_free_lengths {G : Type*} [Group G] [Fintype G]
    [MulAction G E] [MulAction G (E → ℝ)] (μ : Measure (E → ℝ)) (ac : μ ≪ volume)
    (coord : ∀ (g : G) (x : E → ℝ) e, (g • x) (g • e) = x e)
    (faith : ∀ g : G, g ≠ 1 → ∃ e : E, g • e ≠ e) :
    ∀ᵐ x ∂μ, stabilizerSize G x = 1 := by
  classical
  filter_upwards [ae_injective_lengths μ ac] with x hx
  have h (g : G) : g • x = x ↔ g = 1 := by
    refine ⟨fun hg => ?_, fun hg => hg ▸ one_smul G x⟩
    by_contra ne
    obtain ⟨e, he⟩ := faith g ne
    exact he (hx (by simpa [hg] using coord g x e))
  simp [stabilizerSize, h]

theorem continuous_chart_volume {G : Type*} [Group G] [Fintype G]
    [MulAction G E] [MulAction G (E → ℝ)] (μ : Measure (E → ℝ)) (ac : μ ≪ volume)
    (coord : ∀ (g : G) (x : E → ℝ) e, (g • x) (g • e) = x e)
    (faith : ∀ g : G, g ≠ 1 → ∃ e : E, g • e ≠ e)
    {D : Set (E → ℝ)} (selects : Selector G D) (hD : MeasurableSet D)
    (preserves : ∀ g : G, MeasurePreserving (fun x : E → ℝ => g • x) μ μ) :
    μ Set.univ = (Fintype.card G : ENNReal) * μ D :=
  free_volume μ selects hD preserves (ae_free_lengths μ ac coord faith)

end Continuous

section Grid
variable {E : Type*} [Fintype E] [DecidableEq E] (p : Equiv.Perm E)

abbrev CycleIndex := (↥(p.supportᶜ)) ⊕ (↥p.cycleFactorsFinset)

noncomputable def cycleKey (e : E) : CycleIndex p :=
  if h : e ∈ p.support then .inr ⟨p.cycleOf e, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
  else .inl ⟨e, Finset.mem_compl.mpr h⟩

theorem key_surjective : Function.Surjective (cycleKey p) := by
  rintro (⟨e, he⟩ | ⟨c,hc⟩)
  · exact ⟨e, by simp [cycleKey, Finset.mem_compl.mp he]⟩
  · obtain ⟨e, he⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have eq := Equiv.Perm.cycle_is_cycleOf he hc
    have hm := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (eq ▸ hc)
    exact ⟨e, by simp [cycleKey, hm, ← eq]⟩

theorem equal_keys {u v : E} : cycleKey p u = cycleKey p v ↔ p.SameCycle u v := by
  by_cases hu : u ∈ p.support <;> by_cases hv : v ∈ p.support
  · simp [cycleKey, hu, hv, Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support hu hv]
  · simp only [cycleKey, hu, hv, ↓reduceDIte, reduceCtorEq, false_iff]
    intro he
    exact (Equiv.Perm.mem_support.mp hu) (he.apply_eq_self_iff.mpr (Equiv.Perm.notMem_support.mp hv))
  · simp only [cycleKey, hu, hv, ↓reduceDIte, reduceCtorEq, false_iff]
    intro he
    exact (Equiv.Perm.mem_support.mp hv) (he.apply_eq_self_iff.mp (Equiv.Perm.notMem_support.mp hu))
  · simp only [cycleKey, hu, hv, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq]
    exact ⟨fun h => h.sameCycle p, fun h => h.eq_of_left (Equiv.Perm.notMem_support.mp hu)⟩

omit [DecidableEq E] in
theorem constant_on_cycle {C : Type*} {x : E → C} (fix : ∀ e, x (p e) = x e) {u v : E}
    (h : p.SameCycle u v) : x u = x v := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => rfl
  | succ i ih => simpa [pow_succ', fix] using ih

/-- A single color at each cycle determines and is determined by a fixed assignment. -/
noncomputable def fixedColorings (C : Type*) :
    (CycleIndex p → C) ≃ {x : E → C // ∀ e, x (p e) = x e} := by
  let f : (CycleIndex p → C) → {x : E → C // ∀ e, x (p e) = x e} :=
    fun z => ⟨z ∘ cycleKey p, fun e => congrArg z ((equal_keys p).mpr
      (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl p e)))⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro g h eq
    funext i
    obtain ⟨e, rfl⟩ := key_surjective p i
    exact congrFun (congrArg Subtype.val eq) e
  · intro x
    let rep := Function.surjInv (key_surjective p)
    refine ⟨fun i => x.val (rep i), Subtype.ext (funext fun e => ?_)⟩
    exact constant_on_cycle p x.property ((equal_keys p).mp (Function.rightInverse_surjInv _ _))

theorem grid_fixed_card (q : ℕ) :
    Nat.card {x : E → Fin q // ∀ e, x (p e) = x e} = q ^ (Fintype.card E - defect p) := by
  rw [← Nat.card_congr (fixedColorings p (Fin q)), Nat.card_fun, Nat.card_fin]
  congr 1
  classical
  have sup := Finset.card_le_univ p.support
  have cle : ∀ s : Multiset ℕ, (∀ k ∈ s, 1 ≤ k) → s.card ≤ s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro h
      have ha := h a (by simp)
      have hrest := ih (fun k hk => h k (by simp [hk]))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  have len := cle p.cycleType (fun k hk => (Equiv.Perm.two_le_of_mem_cycleType hk).trans' (by decide))
  rw [p.sum_cycleType] at len
  have counts : p.cycleType.card = p.cycleFactorsFinset.card := by simp [Equiv.Perm.cycleType_def]
  have idx : Nat.card (CycleIndex p) = (Fintype.card E - p.support.card) + p.cycleFactorsFinset.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Finset.card_compl]
  rw [idx]
  unfold defect
  omega

end Grid
end LengthPriors
