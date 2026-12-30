module

public import PairedMarkers.Main
public import PairedMarkers.TreeDefs
public import PairedMarkers.Path
public import PairedMarkers.Uniform
public import PairedMarkers.Closure

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset

variable {d n : ℕ}

theorem edge_subprob (B : BlockRates d) (e : Edge d) (he : e.Valid B) (n : ℕ) :
    Subprob (edgeAction n e) :=
  propagation_subprob _ _ (block_valid _ he.1) _ he.2.1

theorem expanded_join {A : Type} [Fintype A] (p q h : A → ℝ)
    (L R : A → A → ℝ) (J : A → A → A → Prop) [∀ a b z, Decidable (J a b z)] :
    (∑ i, p i * ∑ j, q j * ∑ a, ∑ b, ∑ z, if J a b z then L i a * R j b * h z else 0) =
    ∑ z, (∑ a, ∑ b, if J a b z then (∑ i, p i * L i a) * (∑ j, q j * R j b) else 0) * h z := by
  let F := fun i j a b z => if J a b z then p i * q j * L i a * R j b * h z else 0
  have left : (∑ i, p i * ∑ j, q j * ∑ a, ∑ b, ∑ z, if J a b z then L i a * R j b * h z else 0)
      = ∑ i, ∑ j, ∑ a, ∑ b, ∑ z, F i j a b z := by
    simp only [mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro z _
    by_cases hj : J a b z <;> simp [F,hj]
    ring
  rw [left]
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ z, ∑ b, F i j a b z :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ j, ∑ z, ∑ a, ∑ b, F i j a b z :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ z, ∑ j, ∑ a, ∑ b, F i j a b z :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ z, ∑ i, ∑ j, ∑ a, ∑ b, F i j a b z := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro z _
      rw [convolution p q L R (fun a b => J a b z)]
      simp only [F,sum_mul,ite_mul,zero_mul]

theorem pruning_identity (B : BlockRates d) (T : Population n d) (h : State n d → ℝ) :
    enumerate B T h = ∑ z, prune B T z * h z := by
  classical
  induction T generalizing h with
  | sample data =>
    simp only [enumerate,prune,sum_mul]
    rw [sum_comm (s := univ) (t := univ (α := Fin data.size))]
    simp [ite_mul]
  | join L l R r ihL ihR =>
    rw [enumerate,ihL]
    simp_rw [ihR]
    simp only [prune]
    exact expanded_join _ _ _ (fun i j => edgeAction n l i j) (fun i j => edgeAction n r i j)
      SumsTo

theorem joint_sum (B : BlockRates d) (seen : Fin d → Bool)
    (T : Population n d) (h : Legal n (block B) seen → ℝ) :
    joint B seen T h = enumerate B T (extendRoot B seen h) := by
  classical
  let _ := Fintype.ofFinite (Legal n (block B) seen)
  rw [pruning_identity]
  let P := (Allowed (block B) seen : State n d → Prop)
  let U := univ.filter P
  let f := fun z => prune B T z * extendRoot B seen h z
  have hu : ∀ z, z ∈ U ↔ P z := by simp [U]
  have eq : ∑ z ∈ U, f z = ∑ z, f z := by
    apply sum_subset (subset_univ _)
    intro z _ hz
    have no : ¬Allowed (block B) seen z := fun hy => hz ((hu z).mpr hy)
    simp [f,extendRoot,no]
  change (∑ z : Legal n (block B) seen, prune B T z.val * h z) = ∑ z, f z
  rw [←eq]
  have sub := sum_subtype (F := Fintype.ofFinite (Legal n (block B) seen)) U hu f
  rw [sub]
  apply sum_congr rfl
  intro z _
  simp [f,extendRoot,z.property]

theorem joint_likelihood (B : BlockRates d) (hB : B.Valid) (seen : Fin d → Bool)
    (T : Population n d) :
    ∃! w : ℝ, ∃ h : Legal n (block B) seen → ℝ, Harmonic (block B) seen (boundaryWeight B seen) h ∧
      w = joint B seen T h ∧ w = enumerate B T (extendRoot B seen h) := by
  obtain ⟨h,ok,unique⟩ := (block_solution n B hB seen).1
  refine ⟨joint B seen T h,⟨h,ok,rfl,joint_sum B seen T h⟩,?_⟩
  rintro v ⟨g,hg,eq,_⟩
  exact eq.trans (congrArg (joint B seen T) (unique g hg))

theorem ascertainment {A Z : Type} [Fintype A] [Fintype Z] [DecidableEq Z]
    (p : A → ℝ) (readout : A → Z) (selected : Z → Bool)
    (pos : 0 < ∑ a, if selected (readout a) then p a else 0) :
    (∑ z, if selected z then
      (∑ a : {a // readout a = z}, p a.val) /
      (∑ a, if selected (readout a) then p a else 0) else 0) = 1 := by
  let q := fun a => if selected (readout a) then p a else 0
  let m := ∑ a, q a
  have point (z : Z) : (if selected z then
      (∑ a : {a // readout a = z}, p a.val) / m else 0) =
      (∑ a : {a // readout a = z}, q a.val) / m := by
    have val (a : {a // readout a = z}) : q a.val = if selected z then p a.val else 0 := by
      unfold q
      rw [a.property]
    simp_rw [val]
    cases selected z <;> simp
  change (∑ z, if selected z then (∑ a : {a // readout a = z}, p a.val)/m else 0) = 1
  simp_rw [point]
  rw [←sum_div,Fintype.sum_fiberwise]
  exact div_self pos.ne'

end PairedMarkers.Proof
