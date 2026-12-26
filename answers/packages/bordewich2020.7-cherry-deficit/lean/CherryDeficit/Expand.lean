module
public import CherryDeficit.Switch
public import CherryDeficit.Reduce
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree

theorem Reads.respect {X A v t u} (h : Reads X A v t) (iso : Iso t u) : Reads X A v u := by
  induction h generalizing u with
  | leaf x a b => cases iso;exact .leaf _ a b
  | unary a _ ih => exact .unary a (ih iso)
  | fork ne p _ _ ih ij =>
    cases iso with
    | fork a b => exact .fork ne p (ih a) (ij b)
    | swap a b => exact .fork ne.symm (p.trans (Finset.pair_comm ..)) (ij b) (ih a)

theorem expand_read {X D r} (h : Valid X D) (hd : D.order.head? = some r)
    (f : ℕ → Edge) (u) (m : u ∈ X) (k) (depth : D.order.length ≤ D.order.idxOf u+k) :
    Reads X (wires X D r (kept X D f)) (point X D u 0) (treeOf D f k u) := by
  let A := wires X D r (kept X D f)
  induction k generalizing u with
  | zero =>
    have := idxOf_lt_length_iff.mpr ((valid_mem h).mpr m)
    omega
  | succ k ih =>
    let run := fun (q : Edge) (t : Tree) =>
      if f q.1 = (u,q.2) then fork t (treeOf D f k q.1) else t
    have fold (l : List ℕ) (i : ℕ) (eq : (D.slots u).drop i = l)
        (bd : i ≤ (D.slots u).length) :
        Reads X A (point X D u i) ((l.zipIdx i).foldr run (leaf u)) := by
      induction l generalizing i with
      | nil =>
        have b : (D.slots u).length ≤ i := by simpa [Nat.sub_eq_zero_iff_le] using congrArg List.length eq
        rw [show point X D u i = u from ite_eq_right b.not_gt]
        exact .leaf _ m (after_tax m)
      | cons v l rec =>
        have val : (D.slots u)[i]? = some v := by
          rw [←head?_drop,eq];rfl
        obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp val
        have z := rec (i+1) (by rw [←drop_drop,eq];rfl) lt
        have mem : (u,i) ∈ sites X D := site_mem.mpr ⟨m,lt⟩
        have dst : child D (u,i) = v := Option.some.inj ((child_spec mem).symm.trans val)
        rw [show point X D u i = branch X (u,i) from ite_eq_left lt,zipIdx_cons,foldr_cons]
        have p := after_branch (r:=r) (S:=kept X D f) mem
        by_cases b : f v = (u,i)
        · obtain ⟨w,g⟩ := target_mem h mem
          have a := target_other h hd mem
          rw [dst] at w g a
          have incoming := Finset.mem_erase.mpr ⟨a,w⟩
          have childRead := ih v w (by change D.order.idxOf u < D.order.idxOf v at g; omega)
          have sub : Reads X A (ret X v) (treeOf D f k v) := .unary (after_ret incoming) childRead
          have select : (u,i) ∈ kept X D f := Finset.mem_filter.mpr ⟨mem,by rw [dst];exact b⟩
          rw [ite_eq_left select,dst] at p
          simp only [run,ite_eq_left b]
          exact .fork (point_ret m _ _) p z sub
        have miss : (u,i) ∉ kept X D f := fun a =>
          b (by have y := (Finset.mem_filter.mp a).2; rw [dst] at y;exact y)
        rw [ite_eq_right miss] at p
        simp only [run,ite_eq_right b]
        exact .unary p z
    rw [treeOf]
    exact fold (D.slots u) 0 (by simp) (Nat.zero_le _)

theorem head_exists {X D} (hn : 2 ≤ Finset.card X) (h : Valid X D) :
    ∃ r, D.order.head? = some r := by
  cases e : D.order with
  | nil =>
    have t := h.2.1
    rw [e] at t;simp at t;subst X;simp at hn
  | cons x s => exact ⟨_,rfl⟩

theorem expand {X : Finset ℕ} (hn : 2 ≤ X.card) {D : Diagram} (hD : Valid X D) :
    ∃ N, TreeChild X N ∧ ∀ t, DiagramDisplays D t ↔ Displays X N t := by
  obtain ⟨r,hd⟩ := head_exists hn hD
  have m := (valid_mem hD).mp (mem_of_mem_head? hd)
  refine ⟨expansion X D r,full_tree hn hD hd,fun t => ⟨?_,?_⟩⟩
  · rintro ⟨u,eq,f,g,iso⟩
    obtain rfl := Option.some.inj (hd.symm.trans eq)
    have read := expand_read hD hd f r m D.order.length (by omega)
    exact ⟨_,switch_ok hD g,read.respect iso⟩
  rintro ⟨A,s,a⟩
  obtain ⟨f,g,rfl⟩ := switch_choice hn hD hd s
  have read := expand_read hD hd f r m D.order.length (by omega)
  exact ⟨r,hd,f,g,read.unique a⟩

theorem co_rows {X : Finset ℕ} (hn : 2 ≤ X.card) {P : List Tree} (ht : ∀ t ∈ P, On X t) :
    CoDisplay X P ↔ ∃ D, Valid X D ∧ ∀ t ∈ P, Matches D t := by
  constructor
  · rintro ⟨N,h,z⟩
    obtain ⟨D,g,s⟩ := normalize hn h
    exact ⟨D,g,fun t m => (lineage_iff hn g (ht _ m)).mp (s _ (z _ m))⟩
  rintro ⟨D,g,z⟩
  obtain ⟨N,h,s⟩ := expand hn g
  exact ⟨N,h,fun t m => (s t).mp ((lineage_iff hn g (ht _ m)).mpr (z _ m))⟩

theorem binary_reduction {V C : Type} [Fintype V] [Fintype C] (f : Formula V C) :
    let X := taxa (Copy (Node V C))
    let U := tests (parallel (circuit f))
    3 ≤ U.card ∧ (∀ t ∈ U, On X t) ∧ (sat f ↔ CoDisplay X U.toList) := by
  intro X U
  have : Nonempty (Node V C) := ⟨.inl (none,false)⟩
  have onX : ∀ t ∈ U, On X t := full_test (fun i h => no_loop f i.2 h.2)
  refine ⟨enough_tests _,onX,?_⟩
  have hn : 2 ≤ X.card := by
    have sub : ({0,1} : Finset ℕ) ⊆ X :=
      Finset.insert_subset (zero_mem _) (Finset.singleton_subset_iff.mpr (one_mem _))
    simpa using Finset.card_le_card sub
  rw [co_rows hn (fun _ m => onX _ (Finset.mem_toList.mp m))]
  simpa only [Finset.mem_toList] using formula_diagram f

end CherryDeficit
