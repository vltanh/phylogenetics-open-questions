module
public import ClockRegions.Grid
public import ClockRegions.Moving
public import ClockRegions.Block
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {n : ℕ}

theorem nearby (r h t : ℝ) (i j : Fin n → ℕ) (w : Fin n → ℝ)
    (pos : 0 < h) (hw : ∀ k, 0 < w k) (inj : Function.Injective (degree i j t)) :
    ∀ᶠ s in 𝓝 t, ∃ v : Fin n → ℝ, (∀ k, 0 < v k) ∧ ∀ k,
      moment v (nodes r h) (sisters r h s) (i k) (j k) =
        moment w (nodes r h) (sisters r h t) (i k) (j k) := by
  let b := fun s k => (Real.exp (-r * degree i j t k) * (basis i j h t).mulVec w k) /
    Real.exp (-r * degree i j s k)
  have cont : Continuous b := by
    apply continuous_pi
    intro k
    apply Continuous.div continuous_const
    · unfold degree; fun_prop
    · exact fun _ => Real.exp_ne_zero _
  have init : (basis i j h t).mulVec w = b t := by
    funext k
    dsimp only [b]
    rw [mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  filter_upwards [moving_basis _ _ _ w (continuous_basis i j h) cont
    (distinct i j t h pos inj) hw init] with s hv
  obtain ⟨v,hv,eq⟩ := hv
  refine ⟨v,hv,fun k => ?_⟩
  rw [grid_moment,grid_moment,eq]
  exact mul_div_cancel₀ _ (Real.exp_ne_zero _)

theorem indistinguishable (r h t b : ℝ) (i j : Fin n → ℕ) (w : Fin n → ℝ)
    (pos : 0 < h) (hw : ∀ k, 0 < w k) (one : ∑ k, w k = 1) (right : t < b)
    (inj : Function.Injective (degree i j t)) (m : ℕ)
    (covers : ∀ a c : ℕ, a+c ≤ m → ∃ k, i k = a ∧ j k = c) :
    ∃ s ∈ Set.Ioo t b, ∃ v : Fin n → ℝ, (∀ k, 0 < v k) ∧ (∑ k, v k = 1) ∧
      ∀ l : List Term, l.length ≤ m →
        (∑ k, v k * block l (nodes r h k) (sisters r h s k)) =
          ∑ k, w k * block l (nodes r h k) (sisters r h t k) := by
  have ev := (nearby r h t i j w pos hw inj).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi t))
  have range : ∀ᶠ s in 𝓝[>] t, s ∈ Set.Ioo t b := Ioo_mem_nhdsGT right
  obtain ⟨s,hs,v,hv,eq⟩ := (range.and ev).exists
  have allM : ∀ a c : ℕ, a+c ≤ m →
      moment v (nodes r h) (sisters r h s) a c =
      moment w (nodes r h) (sisters r h t) a c := by
    intro a c low
    obtain ⟨k,rfl,rfl⟩ := covers a c low
    exact eq k
  exact ⟨s,hs,v,hv,by simpa [moment,one] using allM 0 0 (by omega),
    block_match _ _ _ _ _ _ m allM⟩


theorem ambiguity (a b r h : ℝ) (age : a < b) (pos : 0 < h) (m : ℕ) :
    let n := Fintype.card (Fin (m+1) × Fin (m+1))
    ∃ t s : ℝ, a < t ∧ t < s ∧ s < b ∧
      ∃ w v : Fin n → ℝ, law w ∧ law v ∧
        ∀ l : List Term, l.length ≤ m →
          (∑ k, v k * block l (nodes r h k) (sisters r h s k)) =
          ∑ k, w k * block l (nodes r h k) (sisters r h t k) := by
  let F := Fin (m+1) × Fin (m+1)
  let N := Fintype.card F
  let e := (Fintype.equivFin F).symm
  let i := fun k : Fin N => (e k).1.val
  let j := fun k : Fin N => (e k).2.val
  let w := fun _ : Fin N => (N:ℝ)⁻¹
  have number : 0 < N := Fintype.card_pos
  have wt (k : Fin N) : 0 < w k := by unfold w; positivity
  have mass : ∑ k, w k = 1 := by
    simp only [w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  obtain ⟨t,irr,lt,gt⟩ := exists_irrational_btwn age
  have inj := distinct_degrees i j t irr (fun x y hx hy =>
    e.injective (Prod.ext (Fin.ext hx) (Fin.ext hy)))
  have allI : ∀ x y : ℕ, x+y ≤ m → ∃ k, i k = x ∧ j k = y := by
    intro x y lim
    refine ⟨e.symm (⟨x,by omega⟩,⟨y,by omega⟩),?_⟩
    simp [i,j]
  obtain ⟨s,hs,v,hv,total,eq⟩ := indistinguishable r h t b i j w pos wt mass gt inj m allI
  exact ⟨t,s,lt,hs.1,hs.2,w,v,⟨fun k => (wt k).le,mass⟩,⟨fun k => (hv k).le,total⟩,eq⟩

end ClockRegions
