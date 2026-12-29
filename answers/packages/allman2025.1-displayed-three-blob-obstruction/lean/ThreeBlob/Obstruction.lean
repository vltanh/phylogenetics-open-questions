module

public import ThreeBlob.TopologyDefs
public import ThreeBlob.Support
public import ThreeBlob.Triangle

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {e : E} {i j : Port}

/-- `lem:core` At a closed fork no arc changes arms. -/
theorem no_movement (hs : N.Star) : ¬N.Moves e i j := by
  rintro ⟨hne,⟨s,hs'⟩,⟨t,ht⟩⟩
  let q := fun a : Port => if a = i then s else t
  obtain ⟨u,hu⟩ := recombine hs q
  exact arm_disjoint hne ((hu i e).mpr (by simpa [q] using hs'))
    ((hu j e).mpr (by simpa [q,hne.symm] using ht))

/-- `lem:core` A tree on the ports has a trivial center. -/
theorem star_of_unique_parents [Fintype V] (N : Network V E)
    (hp : ∀ x b c, N.pick x b = N.pick x c) : N.Star := by
  by_contra hn
  obtain ⟨e,i,j,_,hne,⟨s,hs⟩,⟨t,ht⟩⟩ := move_of_not_star hn
  have he : N.selected s = N.selected t := by
    funext x y
    unfold selected parent
    rw [hp y (s y) (t y)]
  have hu : N.arm s j e = N.arm t j e := by
    unfold arm hits Under
    rw [he,hp (N.head e) (s _) (t _)]
  exact arm_disjoint hne hs (hu.symm ▸ ht)

def visit [DecidableEq V] (N : Network V E) (s : V → Bool) (u : V) : ℕ → V → Bool
  | 0, x => decide (x = u)
  | n+1,x => decide (x = u) || (decide (x ≠ N.root) && visit N s u n (N.parent s x))

theorem visit_iff [DecidableEq V] (N : Network V E) (s : V → Bool) (u v : V)
    (n : ℕ) (hn : N.rank v ≤ n) : N.visit s u n v = true ↔ N.Under s u v := by
  induction n generalizing v with
  | zero =>
    simp only [visit,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact .refl
    intro h
    rcases h.cases_tail with h₀ | ⟨p,_,h₀⟩
    · exact h₀
    have hi := rises (N.parent_link s h₀.1)
    omega
  | succ n ih =>
    simp only [visit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨hne,hv⟩)
      · exact .refl
      have hi := rises (N.parent_link s hne)
      exact .tail ((ih _ (by omega : N.rank (N.parent s v) ≤ n)).mp hv) ⟨hne,rfl⟩
    intro h
    rcases h.cases_tail with he | ⟨p,hp,he⟩
    · exact .inl he
    have hi := rises (N.parent_link s he.1)
    exact .inr ⟨he.1,(ih _ (by omega : N.rank (N.parent s v) ≤ n)).mpr
      (he.2.symm ▸ hp)⟩

end Network

/-- `lem:core` The arc from the upper to lower parent changes arms. -/
theorem triangle_moves : triangle.Moves 2 1 2 := by
  have ht : triangle.TreeArc 2 := by unfold Network.TreeArc; decide
  have hm (s : Node → Bool) (i : Port) :
      triangle.hits s 2 (triangle.tip i) ↔
        triangle.visit s 2 6 (triangle.tip i) = true := by
    rw [ht.used]
    exact (triangle.visit_iff s 2 _ 6
      ((by decide : ∀ i, triangle.rank (triangle.tip i) ≤ 6) i)).symm
  refine ⟨by decide,⟨fun _ => false,?_⟩,fun _ => true,?_⟩ <;>
    unfold Network.arm <;> simp only [hm] <;> decide +kernel

/-- `lem:core` The triangle and its contraction have opposite central status. -/
theorem distinct_status : ¬ triangle.Star ∧ starTree.Star :=
  ⟨fun h => Network.no_movement h triangle_moves,starTree.star_of_unique_parents (by decide)⟩

/-- `lem:core` Raw trees on the species have precisely the chosen edges. -/
theorem core_edges (s : Node → Bool) (t : StarNode → Bool) :
    chosenEdges triangle s = (rawTriangle (s 3)).edges ∧
      chosenEdges starTree t = rawStar.edges := by
  have ht (x : Node) : triangle.parent s x = triangle.parent (fun _ => s 3) x := by
    fin_cases x <;> rfl
  have hu (x : StarNode) : starTree.parent t x = starTree.parent (fun _ => false) x := by
    fin_cases x <;> rfl
  unfold chosenEdges
  simp only [ht,hu]
  cases s 3 <;> decide +kernel

/-- `cor:negative` All grafts on the species give a common reduced topology. -/
theorem core_collapse {α : Type*} (f : Port → ThreeBlob.Tree α) (z : Bool) :
    (rawTriangle z).reduce.graft f = rawStar.reduce.graft f := by
  cases z <;> rfl

/-- `cor:negative` Every quartet CF of the triangle equals the contracted-tree CF. -/
theorem all_quartets {α : Type*} [DecidableEq α] (g : ℝ) (f : Port → ThreeBlob.Tree α) :
    displayedCF g f = quartetCF (rawStar.reduce.graft f) := by
  funext a b c d
  rw [displayedCF,core_collapse,core_collapse,twoMean]
  ring

/-- `cor:negative` No function of the CF table classifies both networks correctly. -/
theorem no_cf_detector {α : Type*} [DecidableEq α] (g : ℝ) (f : Port → ThreeBlob.Tree α) :
    ¬∃ d : (α → α → α → α → ℝ) → Bool,
      (d (displayedCF g f) = true ↔ triangle.Star) ∧
      (d (quartetCF (rawStar.reduce.graft f)) = true ↔ starTree.Star) := by
  rw [all_quartets]
  rintro ⟨d,hd,hd'⟩
  exact distinct_status.1 (hd.mp (hd'.mpr distinct_status.2))

end ThreeBlob
