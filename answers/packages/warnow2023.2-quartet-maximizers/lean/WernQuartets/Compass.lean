module
public import WernQuartets.Median
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

variable {n s : ℕ} {T : TaxonTree n s} {x y z w v : Fin s}

def Step (T : TaxonTree n s) (v x w : Fin s) : Prop :=
  T.graph.Adj v w ∧ onPath T v x w

lemma get_step (T : TaxonTree n s) {v x : Fin s} (ne : v ≠ x) :
    ∃ w, Step T v x w := by
  obtain ⟨p,hp,_⟩ := T.isTree.existsUnique_path v x
  cases p with
  | nil => contradiction
  | @cons v w x e q =>
    exact ⟨_,e,.cons e q,hp,q.support_subset_support_cons e q.start_mem_support⟩

lemma Step.avoid (h : Step T v x w) : ¬onPath T w x v := by
  intro k
  exact h.1.ne (h.2.meet (onPath.start _ _ _) k)

lemma Step.different (h : Step T v x w) (k : Step T v y z) (ne : w ≠ z) :
    onPath T x y v := by
  have through : onPath T w z v :=
    (onPath.extend h.1 z).resolve_left fun p =>
      (onPath.adj k.1 p).elim h.1.ne.symm ne
  have xz := (through.either x).resolve_left h.avoid
  exact (xz.either y).resolve_right fun p => k.avoid p.symm

lemma Step.same (h : Step T v x w) (k : Step T v y w) : ¬onPath T x y v :=
  fun p => h.1.ne.symm (p.meet h.2.symm k.2)

lemma Step.unique (h : Step T v x w) (k : Step T v x z) : w = z := by
  by_contra ne
  have eq := (h.different k ne).self
  subst x
  exact h.1.ne.symm h.2.self

lemma step_iff (h : Step T v x w) (k : Step T v y z) :
    onPath T x y v ↔ w ≠ z := by
  refine ⟨?_,h.different k⟩
  rintro p rfl
  exact h.same k p

def fan (T : TaxonTree n s) (v : Fin s) := univ.filter (T.graph.Adj v)

lemma fan_card (T : TaxonTree n s) (v : Fin s) :
    (fan T v).card = degree T.graph v := by
  have eq : {w | T.graph.Adj v w} = (fan T v : Set (Fin s)) := by ext; simp [fan]
  simp [degree,eq]

lemma fan_mem (h : T.graph.Adj v w) : w ∈ fan T v :=
  mem_filter.mpr ⟨mem_univ _,h⟩

lemma leaf_degree (T : TaxonTree n s) (a : Fin n) :
    (fan T (T.leaf a)).card = 1 := by
  rw [fan_card]
  exact (T.leaf_iff _).mp ⟨a,rfl⟩

lemma no_leaf_between {a b c : Fin n} (h : between T (T.leaf a) b c)
    (ab : a ≠ b) (ac : a ≠ c) : False := by
  obtain ⟨u,hu⟩ := get_step T (T.leaf.injective.ne ab)
  obtain ⟨w,hw⟩ := get_step T (T.leaf.injective.ne ac)
  have mem := fan_mem hu.1
  have mem' := fan_mem hw.1
  obtain ⟨i,hi⟩ := card_eq_one.mp (leaf_degree T a)
  rw [hi,mem_singleton] at mem mem'
  exact (step_iff hu hw).mp h (mem.trans mem'.symm)

lemma median_internal {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : between T v a b) (q : between T v a c) (r : between T v b c) :
    v ∉ Set.range T.leaf := by
  rintro ⟨x,rfl⟩
  by_cases xb : x = b
  · subst x
    exact no_leaf_between q ab.symm bc
  by_cases xa : x = a
  · subst x
    exact no_leaf_between r ab ac
  exact no_leaf_between p xa xb

end WernQuartets
