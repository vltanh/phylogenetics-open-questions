module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

@[expose] public section
noncomputable section
open Finset SimpleGraph
open scoped BigOperators
namespace MultistateLikelihood
universe u
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Actual graph obtained by deleting the designated edges. -/
def cutGraph (G : SimpleGraph V) (D : Finset G.edgeSet) : SimpleGraph V :=
  G.deleteEdges (Subtype.val '' (D : Set G.edgeSet))

/-- Components which contain at least one observed vertex. -/
def occupied (G : SimpleGraph V) (L : Finset V) : Finset G.ConnectedComponent := by
  classical
  exact L.image G.connectedComponentMk

def occupiedCount (G : SimpleGraph V) (L : Finset V) : ℕ := (occupied G L).card

/-- No connected component contains observations of different states. -/
def Compatible {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, G.Reachable x y → χ x = χ y

theorem cutGraph_antitone (G : SimpleGraph V) {A B : Finset G.edgeSet} (h : A ⊆ B) :
    cutGraph G B ≤ cutGraph G A := by
  apply G.deleteEdges_anti
  exact Set.image_mono h

theorem compatible_of_le {r : ℕ} {G H : SimpleGraph V} {L : Finset V} {χ : V → Fin r}
    (h : H ≤ G) (hG : Compatible G L χ) : Compatible H L χ := by
  intro x hx y hy hxy
  exact hG x hx y hy (hxy.mono h)

theorem occupied_image_of_le {G H : SimpleGraph V} (h : H ≤ G) (L : Finset V) :
    (occupied H L).image (ConnectedComponent.map (SimpleGraph.Hom.ofLE h)) = occupied G L := by
  classical
  simp only [occupied, Finset.image_image]
  rfl

theorem occupiedCount_antitone {G H : SimpleGraph V} (h : H ≤ G) (L : Finset V) :
    occupiedCount G L ≤ occupiedCount H L := by
  classical
  unfold occupiedCount
  rw [← occupied_image_of_le h L]
  exact Finset.card_image_le

/-- One uniformly sampled state agrees with every observation in a component. -/
def componentMass {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r)
    (c : G.ConnectedComponent) : ℝ := by
  classical
  exact ∑ a : Fin r, if (∀ x ∈ L, G.connectedComponentMk x = c → χ x = a)
    then (r : ℝ)⁻¹ else 0

/-- The independent-uniform component-colour law, with unobserved components marginalized out. -/
def forestProbability {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r) : ℝ := by
  classical
  exact ∏ c ∈ occupied G L, componentMass G L χ c

theorem componentMass_eq_inv {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r)
    (hχ : Compatible G L χ) {c : G.ConnectedComponent} (hc : c ∈ occupied G L) :
    componentMass G L χ c = (r : ℝ)⁻¹ := by
  classical
  rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
  have hpred : ∀ a : Fin r,
      (∀ y ∈ L, G.connectedComponentMk y = G.connectedComponentMk x → χ y = a) ↔
      a = χ x := by
    intro a
    constructor
    · intro h
      exact (h x hx rfl).symm
    · rintro rfl y hy hxy
      exact hχ y hy x hx (ConnectedComponent.eq.mp hxy)
  unfold componentMass
  simp_rw [hpred]
  simp

theorem componentMass_eq_zero_of_conflict {r : ℕ} (G : SimpleGraph V) (L : Finset V)
    (χ : V → Fin r) {x y : V} (hx : x ∈ L) (hy : y ∈ L)
    (hxy : G.Reachable x y) (hχ : χ x ≠ χ y) :
    componentMass G L χ (G.connectedComponentMk x) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  apply if_neg
  intro h
  have hx' := h x hx rfl
  have hy' := h y hy (ConnectedComponent.sound hxy.symm)
  exact hχ (hx'.trans hy'.symm)

theorem forestProbability_eq {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r) :
    forestProbability G L χ =
      if Compatible G L χ then ((r : ℝ)⁻¹) ^ occupiedCount G L else 0 := by
  classical
  by_cases hχ : Compatible G L χ
  · simp only [if_pos hχ, forestProbability]
    calc
      (∏ c ∈ occupied G L, componentMass G L χ c) =
          ∏ _c ∈ occupied G L, (r : ℝ)⁻¹ :=
        Finset.prod_congr rfl (fun c hc => componentMass_eq_inv G L χ hχ hc)
      _ = _ := by simp [occupiedCount]
  · rw [if_neg hχ]
    unfold Compatible at hχ
    push_neg at hχ
    rcases hχ with ⟨x, hx, y, hy, hxy, hne⟩
    apply Finset.prod_eq_zero (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    exact componentMass_eq_zero_of_conflict G L χ hx hy hxy hne

theorem compatible_cut_univ {r : ℕ} (G : SimpleGraph V) (L : Finset V)
    (χ : V → Fin r) : Compatible (cutGraph G Finset.univ) L χ := by
  classical
  have hc : cutGraph G Finset.univ = ⊥ := by
    apply G.deleteEdges_eq_bot.mpr
    intro e he
    exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
  rw [hc]
  intro x _ y _ h
  have hxy : x = y := by simpa using h
  exact congrArg χ hxy

/-- A purely combinatorial minimum over actual edge deletions. -/
def minimumBlocks {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r) : ℕ :=
  sInf {k | ∃ D : Finset G.edgeSet,
      Compatible (cutGraph G D) L χ ∧ occupiedCount (cutGraph G D) L = k}

theorem minimumBlocks_attained {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r) :
    ∃ D : Finset G.edgeSet, Compatible (cutGraph G D) L χ ∧
      occupiedCount (cutGraph G D) L = minimumBlocks G L χ := by
  have hnonempty : Set.Nonempty {k : ℕ | ∃ D : Finset G.edgeSet,
      Compatible (cutGraph G D) L χ ∧ occupiedCount (cutGraph G D) L = k} :=
    ⟨occupiedCount (cutGraph G Finset.univ) L,
      Finset.univ, compatible_cut_univ G L χ, rfl⟩
  exact Nat.sInf_mem hnonempty

theorem minimumBlocks_le {r : ℕ} (G : SimpleGraph V) (L : Finset V) (χ : V → Fin r)
    (D : Finset G.edgeSet) (h : Compatible (cutGraph G D) L χ) :
    minimumBlocks G L χ ≤ occupiedCount (cutGraph G D) L := by
  exact Nat.sInf_le ⟨D, h, rfl⟩

/-- The transition kernel of copying the parental state or resetting uniformly. -/
def resetKernel {r : ℕ} (q : ℝ) (a b : Fin r) : ℝ :=
  (if a = b then 1 - q else 0) + q * (r : ℝ)⁻¹

theorem resetKernel_symmetric {r : ℕ} (hr : 0 < r) (p : ℝ) (a b : Fin r) :
    resetKernel ((r : ℝ) * p) a b =
      if a = b then 1 - (r - 1 : ℝ) * p else p := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  unfold resetKernel
  by_cases h : a = b <;> simp only [h, if_true, if_false] <;> field_simp <;> ring

end MultistateLikelihood
