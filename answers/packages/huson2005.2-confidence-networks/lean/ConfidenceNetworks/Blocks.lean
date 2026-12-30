module

public import ConfidenceNetworks.Condition

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

variable {m r : ℕ} {A : Type*} [MeasurableSpace A]

theorem product_blocks (ν : Fin m → Fin r → Measure A)
    [∀ i j, IsProbabilityMeasure (ν i j)] :
    (Measure.pi (fun k : Fin m × Fin r => ν k.1 k.2)).map Function.curry =
      Measure.pi (fun i => Measure.pi (ν i)) := by
  let f : (Fin m → Fin r → A) → (Fin m × Fin r → A) := Function.uncurry
  let g : (Fin m × Fin r → A) → (Fin m → Fin r → A) := Function.curry
  have mf : Measurable f := measurable_pi_iff.mpr fun k =>
    (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  have mg : Measurable g := measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun j => measurable_pi_apply (i, j)
  have he : Measure.pi (fun k : Fin m × Fin r => ν k.1 k.2) =
      (Measure.pi (fun i => Measure.pi (ν i))).map f := by
    refine Measure.pi_eq fun S hS => ?_
    have he : f ⁻¹' Set.univ.pi S =
        Set.univ.pi (fun i => Set.univ.pi (fun j => S (i, j))) := by
      ext x
      simp [f, Prod.forall]
    rw [Measure.map_apply mf (MeasurableSet.univ_pi hS), he, Measure.pi_pi,
      Fintype.prod_prod_type]
    exact prod_congr rfl fun i _ => Measure.pi_pi _ _
  rw [he, Measure.map_map mg mf, show g ∘ f = id from rfl, Measure.map_id]

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Sample.blocks_sample {X : Ω → Fin n → A} (h : Sample μ X)
    (e : Fin m × Fin r ↪ Fin n) : Sample μ (fun ω => blocks e (X ω)) := by
  let ν := fun i j => μ.map fun ω => X ω (e (i,j))
  have hν (i j) : IsProbabilityMeasure (ν i j) := by
    constructor
    dsimp only [ν]
    rw [Measure.map_apply (h.row _) MeasurableSet.univ]
    simp
  have e_i (i : Fin m) : Function.Injective (fun j => e (i,j)) := fun _ _ he =>
    (Prod.mk.inj (e.injective he)).2
  have hm (i : Fin m) : Measurable (fun ω => blocks e (X ω) i) :=
    measurable_pi_iff.mpr fun j => h.row (e (i,j))
  have h1 (i : Fin m) : (μ.map fun ω => blocks e (X ω) i) = Measure.pi (ν i) :=
    (h.indep.precomp (e_i i)).map_fun_eq_pi_map fun j => (h.row (e (i,j))).aemeasurable
  refine ⟨measurable_pi_iff.mpr hm, ?_, ?_⟩
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
    have he' := (h.indep.precomp e.injective).map_fun_eq_pi_map fun k =>
      (h.row (e k)).aemeasurable
    have mg : Measurable (Function.curry : (Fin m × Fin r → A) → (Fin m → Fin r → A)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i, j)
    have eq := product_blocks ν
    have eq' : (μ.map fun ω k => X ω (e k)) =
        Measure.pi (fun k : Fin m × Fin r => ν k.1 k.2) := he'
    rw [← eq', Measure.map_map mg (measurable_pi_iff.mpr fun k => h.row (e k))] at eq
    simp only [h1]
    exact eq
  · intro i d
    rw [h1, h1]
    exact congrArg Measure.pi (funext fun j => h.same (e (i,j)) (e (d,j)))

theorem arrange_zero (hm : 0 < m) (hr : 0 < r) (h : m * r ≤ n) (hn : 0 < n) :
    arrange m r h (base hm, base hr) = base hn := by
  ext
  simp [arrange, base, finProdFinEquiv]

end ConfidenceNetworks
