module
public import WernQuartets.Basic
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

open SimpleGraph

def disjointPaths {n s : ℕ} (T : TaxonTree n s) : Rule (Fin n) :=
  fun a b c d => ∀ v, ¬ (onPath T (T.leaf a) (T.leaf b) v ∧
    onPath T (T.leaf c) (T.leaf d) v)

variable {n s : ℕ} {T : TaxonTree n s} {x y z w v : Fin s}

lemma onPath.mem (h : onPath T x y v) (p : T.graph.Walk x y) (hp : p.IsPath) :
    v ∈ p.support := by
  obtain ⟨q,hq,h⟩ := h
  rwa [(T.isTree.existsUnique_path _ _).unique hp hq]

lemma onPath.symm (h : onPath T x y v) : onPath T y x v := by
  obtain ⟨p,hp,m⟩ := h
  exact ⟨p.reverse,(Walk.isPath_reverse_iff _).mpr hp,by simpa using m⟩

lemma onPath.start (T : TaxonTree n s) (x y : Fin s) : onPath T x y x := by
  obtain ⟨p,hp,_⟩ := T.isTree.existsUnique_path x y
  exact ⟨p,hp,p.start_mem_support⟩

lemma onPath.stop (T : TaxonTree n s) (x y : Fin s) : onPath T x y y :=
  (onPath.start T _ _).symm

lemma onPath.self (h : onPath T x x v) : v = x := by
  simpa using h.mem .nil .nil

lemma onPath.sub (h : onPath T x y z) (k : onPath T x z v) : onPath T x y v := by
  obtain ⟨p,hp,m⟩ := h
  exact ⟨p,hp,p.support_takeUntil_subset_support m (k.mem _ (hp.takeUntil m))⟩

lemma onPath.either (h : onPath T x y v) (z : Fin s) :
    onPath T x z v ∨ onPath T z y v := by
  obtain ⟨p,hp,_⟩ := T.isTree.existsUnique_path x z
  obtain ⟨q,hq,_⟩ := T.isTree.existsUnique_path z y
  have m := (p.append q).support_bypass_subset_support (h.mem _ (p.append q).bypass_isPath)
  rw [Walk.mem_support_append_iff] at m
  exact m.imp (fun e => ⟨p,hp,e⟩) (fun e => ⟨q,hq,e⟩)

lemma onPath.meet (h : onPath T x y z) (l : onPath T x z v) (r : onPath T z y v) :
    v = z := by
  obtain ⟨p,hp,m⟩ := h
  obtain ⟨a,b,rfl⟩ := Walk.mem_support_iff_exists_append.mp m
  have left := l.mem a hp.of_append_left
  have right := r.mem b hp.of_append_right
  have nodup := hp.support_nodup
  rw [Walk.support_append,List.nodup_append] at nodup
  by_contra ne
  have inv : v ∈ b.support.tail := by
    cases b <;> simp_all
  exact nodup.2.2 v left v inv rfl

lemma onPath.extend (e : T.graph.Adj x y) (z : Fin s) :
    onPath T x z y ∨ onPath T y z x := by
  by_cases h : onPath T y z x
  · exact .inr h
  obtain ⟨p,hp,_⟩ := T.isTree.existsUnique_path y z
  exact .inl ⟨.cons e p,hp.cons (fun m => h ⟨p,hp,m⟩),
    by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support⟩

lemma onPath.adj (e : T.graph.Adj x y) (h : onPath T x y v) : v = x ∨ v = y := by
  simpa using h.mem (.cons e .nil) (.cons .nil (by simpa using e.ne))

lemma onPath.median (T : TaxonTree n s) (x y z : Fin s) :
    ∃ v, onPath T x y v ∧ onPath T x z v ∧ onPath T y z v := by
  obtain ⟨p,hp,_⟩ := T.isTree.existsUnique_path x y
  have aux {u w : Fin s} (q : T.graph.Walk u w) (a : onPath T x z u) (b : onPath T y z w) (inc : ∀ t ∈ q.support, onPath T x y t) :
      ∃ v ∈ q.support, onPath T x z v ∧ onPath T y z v := by
    induction q with
    | nil => exact ⟨_,Walk.start_mem_support _,a,b⟩
    | @cons u w t e q ih =>
      by_cases hw : onPath T x z w
      · obtain ⟨v,m,l,r⟩ := ih hw b (fun t ht => inc _ (q.support_subset_support_cons e ht))
        exact ⟨v,by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ m,l,r⟩
      have hu := (onPath.extend e z).resolve_left
        (fun h => hw (a.symm.sub h.symm).symm)
      by_cases hw' : onPath T y z w
      · exact ⟨u,Walk.start_mem_support _,a,(hw'.symm.sub hu.symm).symm⟩
      have inside : onPath T x y w := inc _ (q.support_subset_support_cons e q.start_mem_support)
      exact (hw ((inside.either z).resolve_right fun h => hw' h.symm)).elim
  obtain ⟨v,m,l,r⟩ := aux p (onPath.start _ _ _) (onPath.start _ _ _) (fun _ h => ⟨p,hp,h⟩)
  exact ⟨v,⟨p,hp,m⟩,l,r⟩

end WernQuartets
