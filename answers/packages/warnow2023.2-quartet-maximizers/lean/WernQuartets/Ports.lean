module
public import WernQuartets.Junction
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

variable {n s : ℕ} {T : TaxonTree n s} {x y z w v : Fin s}

lemma leaf_in_branch (e : T.graph.Adj v w) :
    ∃ a, Step T v (T.leaf a) w := by
  let reach (x : Fin s) := univ.filter (onPath T v x)
  let region := univ.filter fun u => Step T v u w
  have init : w ∈ region := mem_filter.mpr ⟨mem_univ _,e,onPath.stop T _ _⟩
  obtain ⟨u,hu,top⟩ := exists_max_image region (fun x => (reach x).card) ⟨w,init⟩
  have t := (mem_filter.mp hu).2
  by_cases leaf : u ∈ Set.range T.leaf
  · obtain ⟨a,rfl⟩ := leaf
    exact ⟨a,t⟩
  have many : 1 < (fan T u).card := by
    rw [fan_card]
    exact lt_of_lt_of_le (by decide : 1 < 3) (T.reduced u leaf)
  have uv : u ≠ v := by
    rintro rfl
    exact e.ne.symm t.2.self
  obtain ⟨a,ha⟩ := get_step T uv
  obtain ⟨b,hb,ne⟩ := exists_mem_ne many a
  have edge := (mem_filter.mp hb).2
  have out : ¬onPath T u v b := fun h => ne (Step.unique ⟨edge,h⟩ ha)
  have ub := ((onPath.extend edge v).resolve_left out).symm
  have mem : b ∈ region := mem_filter.mpr ⟨mem_univ _,e,ub.sub t.2⟩
  have sub : reach u ⊂ reach b := by
    constructor
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,ub.sub (mem_filter.mp hz).2⟩
    · intro back
      exact out ((mem_filter.mp (back (mem_filter.mpr
        ⟨mem_univ b,onPath.stop T v b⟩))).2.symm)
  exact ((not_lt.mpr (top b mem)) (card_lt_card sub)).elim

variable (S : Scaffold n s) (i : Fin S.count)

lemma center_off : S.center i ∉ Set.range S.tree.leaf := by
  intro r
  have d := (S.tree.leaf_iff _).mp r
  have lo := S.large i
  rw [S.center_degree] at d
  omega

lemma port_adj (u : Fin (S.size i)) : S.tree.graph.Adj (S.center i) (S.port i u) :=
  (S.port_iff i _).mp ⟨u,rfl⟩

lemma find_port (a : Fin n) : ∃ j, Step S.tree (S.center i) (S.tree.leaf a) (S.port i j) := by
  obtain ⟨u,h⟩ := step_to_leaf a (center_off S i)
  obtain ⟨j,rfl⟩ := (S.port_iff i _).mpr h.1
  exact ⟨j,h⟩

def via (a : Fin n) : Fin (S.size i) := (find_port S i a).choose

lemma via_spec (a : Fin n) :
    Step S.tree (S.center i) (S.tree.leaf a) (S.port i (via S i a)) :=
  (find_port S i a).choose_spec

lemma via_iff (a : Fin n) (u : Fin (S.size i)) :
    onPath S.tree (S.center i) (S.tree.leaf a) (S.port i u) ↔ via S i a = u := by
  refine ⟨fun h => (S.port i).injective ((via_spec S i a).unique ⟨port_adj _ _ _,h⟩),?_⟩
  rintro rfl
  exact (via_spec _ _ _).2

def sample (u : Fin (S.size i)) : Fin n := (leaf_in_branch (port_adj S i u)).choose

lemma via_sample (u : Fin (S.size i)) : via S i (sample S i u) = u :=
  (via_iff _ _ _ _).mp (leaf_in_branch (port_adj S i u)).choose_spec.2

lemma sample_inj : Function.Injective (sample S i) :=
  Function.LeftInverse.injective (via_sample S i)

lemma via_between (a b : Fin n) :
    between S.tree (S.center i) a b ↔ via S i a ≠ via S i b := by
  rw [between,step_iff (via_spec S i a) (via_spec S i b),(S.port i).injective.ne_iff]

end WernQuartets
