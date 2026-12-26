module
public import ShortTBR.Concentration
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

def shortWords (y : ℝ) := ⋃ k ∈ Set.Icc 2 5, {t | Word y k t}
def biases (y : ℝ) : Set ℝ := {low y,corr y}
def farMargin (y : ℝ) (a : Pt) (b : ℝ) :=
  floorJ y-b*((3-2*corr y)*(corr y)^6)-scalar a b

def doubleMargin (y : ℝ) (a b : Pt) :=
  floorJ y ^ 2 * (1-low y^2 / corr y) - cost (corr y) a b

def nniMargin (y : ℝ) := (base y)^3*minimum (low y) (corr y)/2

structure Margin (y z : ℝ) : Prop where
  pos : 0 < z
  small : ∀ k t, 2 ≤ k → k ≤ 5 → Word y k t →
    ∀ b, b = low y ∨ b = corr y → z ≤ premium t b
  far : ∀ a b, oldCorner y a → (b = low y ∨ b = corr y) → z ≤ farMargin y a b
  pair : ∀ a b, oldCorner y a → oldCorner y b → z ≤ doubleMargin y a b
  nni : z ≤ nniMargin y

theorem rectangle_floor {α β : Type} {s : Set α} {t : Set β} (a : s.Finite)
    (b : t.Finite) (f : α → β → ℝ) (h : ∀ i ∈ s, ∀ j ∈ t, 0 < f i j) :
    ∃ z, 0 < z ∧ ∀ i ∈ s, ∀ j ∈ t, z ≤ f i j := by
  have k := a.prod b
  by_cases e : k.toFinset.Nonempty
  · obtain ⟨⟨u,v⟩,m,r⟩ := exists_min_image k.toFinset (fun x => f x.1 x.2) e
    have g := k.mem_toFinset.mp m
    exact ⟨_,h _ g.1 _ g.2,fun i hi j hj => r (i,j) (k.mem_toFinset.mpr ⟨hi,hj⟩)⟩
  exact ⟨1,by norm_num,fun i hi j hj => False.elim (e ⟨(i,j),k.mem_toFinset.mpr ⟨hi,hj⟩⟩)⟩

theorem vertices_finite (y : ℝ) : {a | vertex y a}.Finite :=
  ((Set.finite_singleton _).union ((Set.finite_singleton _).union (Set.finite_singleton _)))

theorem words_finite (y : ℝ) (k : ℕ) : {t | Word y k t}.Finite := by
  have a := vertices_finite y
  induction k with
  | zero =>
    apply (Set.Finite.image2 atEnd a a).subset
    intro t h
    cases h with
    | last l r => exact ⟨_,l,_,r,rfl⟩
  | succ k ih =>
    apply (Set.Finite.image2 (advance (corr y)) a ih).subset
    intro t h
    cases h with
    | cons l r => exact ⟨_,l,_,r,rfl⟩

theorem margin_exists (y : ℝ) (hy : 0 < y) (test : Tests y)
    (ok : (corr y)^2 < 2*low y-(low y)^2) : ∃ z, Margin y z := by
  obtain ⟨s,_,x,d,h⟩ := limits hy
  have a : (shortWords y).Finite :=
    (Set.finite_Icc _ _).biUnion (fun k _ => words_finite y k)
  have b : (biases y).Finite := (Set.finite_singleton _).insert _
  have f := vertices_finite y
  have t : {v | oldCorner y v}.Finite := by
    refine (Set.Finite.image2 attach f f).subset ?_
    rintro v ⟨i,j,u,w,rfl⟩
    exact ⟨i,u,j,w,rfl⟩
  obtain ⟨z,hz,tz⟩ := rectangle_floor a b premium (by
    intro v hv e he
    obtain ⟨k,hk,c⟩ := Set.mem_iUnion₂.mp hv
    exact test.small k v hk.1 hk.2 c e he)
  obtain ⟨u,hu,tu⟩ := rectangle_floor t b (farMargin y)
    (fun i hi j hj => sub_pos.mpr (test.far i j hi hj))
  obtain ⟨w,hw,tw⟩ := rectangle_floor t t (doubleMargin y)
    (fun i hi j hj => sub_pos.mpr (test.pair i j hi hj))
  have n : 0 < nniMargin y := by
    have m : 0 < minimum (low y) (corr y) :=
      lt_min (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h)) (by positivity))
        (mul_pos (x.trans d) (sub_pos.mpr ok))
    unfold nniMargin
    positivity
  refine ⟨min (min z u) (min w (nniMargin y)),lt_min (lt_min hz hu) (lt_min hw n),?_,?_,?_,?_⟩
  · exact fun k v l r g e m => (min_le_left _ _).trans ((min_le_left _ _).trans
      (tz v (Set.mem_iUnion₂.mpr ⟨k,⟨l,r⟩,g⟩) e m))
  · exact fun i j l r => (min_le_left _ _).trans ((min_le_right _ _).trans (tu i l j r))
  · exact fun i j l r => (min_le_right _ _).trans ((min_le_left _ _).trans (tw i l j r))
  exact (min_le_right _ _).trans (min_le_right _ _)

end ShortTBR
