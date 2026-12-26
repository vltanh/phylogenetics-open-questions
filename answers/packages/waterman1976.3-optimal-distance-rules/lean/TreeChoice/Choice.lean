module
public import TreeChoice.Minimum
public import TreeChoice.Decision
public import TreeChoice.Coding
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

variable {X B K A : Type} [Fintype K]

theorem chamber (P : X → B → Set (K → ℕ)) (ne : ∀ x j, (P x j).Nonempty)
    (w u : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hu : ∀ k, 0 ≤ u k)
    (same : orderOn (pool P) w u) : refines (values P w) (values P u) := by
  have sub (x j) : minimalCounts (P x j) ⊆ pool P :=
    fun _ h => Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨j,h⟩⟩
  intro x y h
  funext j
  obtain ⟨p,hp,a,b⟩ := same_minimum _ _ (sub x j) w u hw hu (ne x j) same
  obtain ⟨q,hq,c,d⟩ := same_minimum _ _ (sub y j) w u hw hu (ne y j) same
  have eq := a.symm.trans ((congrFun h j).trans c)
  exact b.trans ((le_antisymm ((same p hp q hq).mp eq.le)
    ((same q hq p hp).mp eq.ge)).trans d.symm)

theorem representatives (V : Set (K → ℕ)) (fin : V.Finite) (W : Set (K → ℝ)) :
    ∃ R : Set (K → ℝ), R.Finite ∧ R ⊆ W ∧ ∀ w ∈ W, ∃ u ∈ R, orderOn V w u := by
  let _ := fin.fintype
  let rel := fun (w : W) (a b : V) => price w.val a.val ≤ price w.val b.val
  let F := Set.range rel
  choose pick eq using fun t : F => t.property
  refine ⟨Set.range (fun t => (pick t).val), Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (pick t).property
  intro w hw
  let t : F := ⟨rel ⟨w,hw⟩,⟨⟨w,hw⟩,rfl⟩⟩
  refine ⟨_,⟨t,rfl⟩,?_⟩
  intro p hp q hq
  exact iff_of_eq (congrFun (congrFun (eq t).symm ⟨p,hp⟩) ⟨q,hq⟩)

theorem reduce [Finite X] [Finite B] [Nonempty A]
    (P : X → B → Set (K → ℕ)) (ne : ∀ x j, (P x j).Nonempty)
    (W : Set (K → ℝ)) (nn : ∀ w ∈ W, ∀ k, 0 ≤ w k) :
    ∃ R : Set (K → ℝ), R.Finite ∧ R ⊆ W ∧
      ∀ w ∈ W, ∃ u ∈ R, ∀ r : X → A, feasible (values P w) r ↔ feasible (values P u) r := by
  obtain ⟨R,fin,sub,cover⟩ := representatives _ (finite_pool P) W
  refine ⟨R,fin,sub,fun w hw => ?_⟩
  obtain ⟨u,hu,eq⟩ := cover w hw
  have rev : orderOn (pool P) u w := fun p a q b => (eq p a q b).symm
  refine ⟨u,hu,fun r => ⟨?_,?_⟩⟩
  · rintro ⟨f,rfl⟩
    exact emulate _ _ (chamber P ne u w (nn u (sub hu)) (nn w hw) rev) f
  · rintro ⟨f,rfl⟩
    exact emulate _ _ (chamber P ne w u (nn w hw) (nn u (sub hu)) eq) f

theorem best_choice [Finite X] [Finite B] [Fintype A] [Nonempty A]
    (P : X → B → Set (K → ℕ)) (ne : ∀ x j, (P x j).Nonempty)
    (W : Set (K → ℝ)) (nn : ∀ w ∈ W, ∀ k, 0 ≤ w k) (hw : W.Nonempty) :
    ∃ R : Set (K → ℝ), R.Finite ∧ R ⊆ W ∧
      ∀ risk : (X → A) → ℝ, ∃ u ∈ R, ∃ f : (B → ℝ) → A,
      ∀ w ∈ W, ∀ g : (B → ℝ) → A, risk (f ∘ values P u) ≤ risk (g ∘ values P w) := by
  obtain ⟨R,fin,sub,cover⟩ := reduce (A := A) P ne W nn
  refine ⟨R,fin,sub,fun risk => ?_⟩
  let S := {r : X → A | ∃ w ∈ W, feasible (values P w) r}
  have F := S.toFinite
  have h : F.toFinset.Nonempty := by
    obtain ⟨w,mem⟩ := hw
    exact ⟨_,F.mem_toFinset.mpr ⟨w,mem,fun _ => Classical.arbitrary A,rfl⟩⟩
  obtain ⟨r,hr,low⟩ := exists_min_image _ risk h
  obtain ⟨w,mem,e⟩ := F.mem_toFinset.mp hr
  obtain ⟨u,hu,iff⟩ := cover w mem
  obtain ⟨f,rfl⟩ := (iff r).mp e
  exact ⟨u,hu,f,fun v hv g => low _ (F.mem_toFinset.mpr ⟨v,hv,g,rfl⟩)⟩

end TreeChoice
