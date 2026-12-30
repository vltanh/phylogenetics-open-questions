module

public import OrientedBlocks.WordSums
public import OrientedBlocks.Pgf

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {em : Emissions σ} {z : ℝ} {f : Mass}

theorem mix_sum {ι κ : Type} {h : ι → κ → ℝ} {a : ι → ℝ} {t : ℝ}
    (hn : ∀ i k, 0 ≤ h i k) (hs : ∀ i, HasSum (h i) (a i)) (ha : HasSum a t) :
    HasSum (fun k => ∑' i, h i k) t := by
  have sm : Summable (Function.uncurry h) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry h) (fun p => hn p.1 p.2)).mpr
    exact ⟨fun i => (hs i).summable,
      ha.summable.congr fun i => (hs i).tsum_eq.symm⟩
  have sum : HasSum (Function.uncurry h) t := by
    rw [sm.hasSum_iff,sm.tsum_prod]
    exact (ha.congr_fun fun i => (hs i).tsum_eq).tsum_eq
  have swap := (Equiv.prodComm κ ι).hasSum_iff.mpr sum
  exact swap.prod_fiberwise (fun k => (swap.summable.prod_factor k).hasSum)

theorem length_lift {κ : Type} {g : κ → ℝ} (l : κ → ℕ) (P : κ → Prop)
    [DecidablePred P] (h : ∀ k, 0 ≤ g k)
    (hs : ∀ n, HasSum (fun k => if l k = n ∧ P k then g k else 0) 1)
    (hf : positiveLength f) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k => if P k then f (l k)*g k*z^(l k) else 0) (pgf f z) := by
  let H := fun n k => f n * z^n * (if l k = n ∧ P k then g k else 0)
  have hh (n k) : 0 ≤ H n k :=
    mul_nonneg (mul_nonneg (hf.1.1 _) (pow_nonneg hz.1 _)) (ite_nonneg (h k) le_rfl)
  have ho (n : ℕ) : HasSum (H n) (f n * z^n) := by
    simpa only [H,mul_one] using (hs n).mul_left (f n * z^n)
  refine (mix_sum hh ho (pgf_sum hf.1 hz)).congr_fun (fun k => ?_)
  rw [tsum_eq_single (l k) (fun j hj => by simp [H,Ne.symm hj])]
  by_cases h : P k <;> simp [h,H]
  ring

theorem unilateral_sum [Fintype σ] (he : validEmissions em) (hf : positiveLength f)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun x : List σ => f x.length*wordWeight em x*z^x.length) (pgf f z) := by
  simpa only [ite_true] using length_lift (g := wordWeight em) List.length (fun _ => True) (fun k => (word_positive he k).le)
    (fun n => by simpa using word_sum he n) hf hz

theorem diagonal_sum [Fintype σ] (he : validEmissions em) (hf : positiveLength f)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun p : WordPair σ => if p.1.length = p.2.length then
      f p.1.length*sharedWord em p*z^p.1.length else 0) (pgf f z) := by
  refine length_lift (g := sharedWord em) (fun p => p.1.length) (fun p => p.1.length = p.2.length)
    (shared_nonneg he) (fun n => ?_) hf hz
  apply (shared_sum he n).congr_fun
  intro p
  by_cases hp : p.1.length = n <;> simp [hp,eq_comm]

theorem first_axis {F : List σ → ℝ} {a : ℝ} (h : HasSum F a) :
    HasSum (fun p : WordPair σ => if p.2.length = 0 then F p.1 else 0) a := by
  let g : List σ → WordPair σ := fun x => (x,[])
  have inj : Function.Injective g := fun _ _ he => congrArg Prod.fst he
  apply (inj.hasSum_iff ?_).mp
  · exact h.congr_fun (fun x => by simp [g])
  · rintro ⟨x,_|_⟩ hx
    · exact (hx ⟨x,rfl⟩).elim
    · simp

theorem second_axis {F : List σ → ℝ} {a : ℝ} (h : HasSum F a) :
    HasSum (fun p : WordPair σ => if p.1.length = 0 then F p.2 else 0) a := by
  exact (Equiv.prodComm (List σ) (List σ)).hasSum_iff.mpr (first_axis h)
end OrientedBlocks
