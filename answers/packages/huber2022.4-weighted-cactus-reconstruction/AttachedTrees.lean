module
public import Coordinates
@[expose] public section
namespace WeightedSunlet

/-- Distance to other ports, together with the unique-path distances within
one component, supplies the complete augmented tree metric at that port. -/
def augmented {X I : Type*} (branch : X → I) (i : I) (inside : X → X → ℝ) (arm : X → ℝ) :
    Option {x : X // branch x=i} → Option {x : X // branch x=i} → ℝ
  | none,none => 0
  | none,some x | some x,none => arm x
  | some x,some y => inside x y

theorem partition_by_counts {X I J : Type*} (f : X → I) (g : X → J) (count : X → X → ℕ)
    (one : ∀ x y, x≠y → (count x y=1 ↔ f x=f y))
    (two : ∀ x y, x≠y → (count x y=1 ↔ g x=g y)) (x y : X) : f x=f y ↔ g x=g y := by
  by_cases eq:x=y
  · simp [eq]
  · exact (one x y eq).symm.trans (two x y eq)

/-- After identifying the port blocks from path multiplicities, equality of
full observations forces equality of the circle, every taxon arm and every
weighted tree metric augmented by its attachment port. -/
theorem whole_unicycle {X I : Type*} (branch : X → I) (rep : I → X)
    (repPort : ∀ i, branch (rep i)=i) (obs : Fin 4 → Triple) {C K : ℝ}
    (one : FourRealization obs C) (two : FourRealization obs K)
    (p q : I → ℝ) (u v : X → ℝ) (inA inB : X → X → ℝ)
    (root mark : I) (x0 : p root=0) (y0 : q root=0)
    (points : ∀ i, 0≤p i ∧ p i<C) (others : ∀ i, 0≤q i ∧ q i<K)
    (positive : 0<p mark ∧ 0<q mark) (land : 2*p mark<C ∧ 2*q mark<K)
    (room : ∀ i : I, ∃ j k : I, i≠j ∧ i≠k ∧ j≠k)
    (lo : ∀ x y, branch x≠branch y →
      low C (p (branch x)) (p (branch y)) (u x) (u y)=low K (q (branch x)) (q (branch y)) (v x) (v y))
    (hi : ∀ x y, branch x≠branch y →
      high C (p (branch x)) (p (branch y)) (u x) (u y)=high K (q (branch x)) (q (branch y)) (v x) (v y))
    (inside : ∀ x y, branch x = branch y → inA x y=inB x y) :
    C=K ∧ p=q ∧ u=v ∧ ∀ i, augmented branch i inA u=augmented branch i inB v := by
  have lift (i j : I) (ne : i≠j) : branch (rep i)≠branch (rep j) := by simpa only [repPort] using ne
  obtain ⟨eqC,coords,arms⟩ := weighted_records obs one two p q (u ∘ rep) (v ∘ rep) root mark
    x0 y0 points others positive land room
    (fun i j n => by simpa only [repPort,Function.comp_apply] using lo _ _ (lift i j n))
    (fun i j n => by simpa only [repPort,Function.comp_apply] using hi _ _ (lift i j n))
  subst K;subst q
  have allArms : u=v := by
    funext x
    obtain ⟨j,k,ij,_,_⟩ := room (branch x)
    have diff : branch x ≠ branch (rep j) := by simpa only [repPort] using ij
    have a := sum_row C (p (branch x)) (p (branch (rep j))) (u x) (u (rep j))
    have b := sum_row C (p (branch x)) (p (branch (rep j))) (v x) (v (rep j))
    rw [lo x (rep j) diff,hi x (rep j) diff] at a
    have agree : u (rep j) = v (rep j) := congrFun arms j
    linarith
  subst v;refine ⟨rfl,rfl,rfl,?_⟩
  intro i; funext a b
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y => exact inside x y (x.property.trans y.property.symm)

end WeightedSunlet
