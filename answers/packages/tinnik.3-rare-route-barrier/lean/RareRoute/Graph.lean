import Mathlib

/-!
# Literal single-blob ladder

`k` counts the added ears.  The network has `r = k+1` hybrid vertices and
`n = k+4` leaves.  The constructors `side i` and `z i` represent the paper's
S_(i+1) and z_(i+1).  No connectivity or absence-of-bridges hypothesis is
assumed.  The deleted-edge paths below are derived from the literal arcs.

This file is a source-reviewed Lean draft; it has not been compiled.
-/

namespace RareRoute.Graph

inductive Vertex (k : ℕ) where
  | root : Fin (k+1) → Vertex k
  | hybrid : Fin (k+1) → Vertex k
  | side : Fin k → Vertex k
  | z : Fin k → Vertex k
  | u | aNode | cNode | a | b | c | x
  deriving DecidableEq, Fintype, Repr

inductive CoreArc (k : ℕ) where
  | ru | rc | ua | ah | ch
  | up : Fin k → CoreArc k
  | side : Fin k → CoreArc k
  | down : Fin k → CoreArc k
  | chain : Fin k → CoreArc k
  deriving DecidableEq, Fintype, Repr

inductive Arc (k : ℕ) where
  | core : CoreArc k → Arc k
  | a | b | c | x
  | z : Fin k → Arc k
  deriving DecidableEq, Fintype, Repr

variable {k : ℕ}

def CoreArc.src : CoreArc k → Vertex k
  | .ru => .root 0
  | .rc => .root 0
  | .ua => .u
  | .ah => .aNode
  | .ch => .cNode
  | .up i => .root i.succ
  | .side i => .root i.succ
  | .down i => .side i
  | .chain i => .hybrid i.castSucc

def CoreArc.dst : CoreArc k → Vertex k
  | .ru => .u
  | .rc => .cNode
  | .ua => .aNode
  | .ah => .hybrid 0
  | .ch => .hybrid 0
  | .up i => .root i.castSucc
  | .side i => .side i
  | .down i => .hybrid i.succ
  | .chain i => .hybrid i.succ

def CoreArc.stage : CoreArc k → ℕ
  | .ru | .rc | .ua | .ah | .ch => 0
  | .up i | .side i | .down i | .chain i => i.val+1

def Arc.src : Arc k → Vertex k
  | .core e => e.src
  | .a => .aNode
  | .b => .u
  | .c => .cNode
  | .x => .hybrid (Fin.last k)
  | .z i => .side i

def Arc.dst : Arc k → Vertex k
  | .core e => e.dst
  | .a => .a
  | .b => .b
  | .c => .c
  | .x => .x
  | .z i => .z i

def Directed (u v : Vertex k) : Prop :=
  ∃ e : Arc k, e.src = u ∧ e.dst = v

def CoreAdj (u v : Vertex k) : Prop :=
  ∃ e : CoreArc k, (e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u)

def Adj (u v : Vertex k) : Prop :=
  ∃ e : Arc k, (e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u)

def DeletedCoreAdj (bad : CoreArc k) (u v : Vertex k) : Prop :=
  ∃ e : CoreArc k, e ≠ bad ∧
    ((e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u))

def IsCore : Vertex k → Prop
  | .root _ | .hybrid _ | .side _ | .u | .aNode | .cNode => True
  | _ => False

def IsLeaf : Vertex k → Prop
  | .a | .b | .c | .x | .z _ => True
  | _ => False

def rank : Vertex k → ℕ
  | .root i => k - i.val
  | .u => k+1
  | .aNode | .cNode => k+2
  | .side _ => k+1
  | .hybrid i => k+3+i.val
  | _ => 2*k+5

theorem arc_rank_increases (e : Arc k) : rank e.src < rank e.dst := by
  cases e with
  | core e =>
    cases e <;> simp [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst, rank] <;> omega
  | a => simp [Arc.src, Arc.dst, rank]; omega
  | b => simp [Arc.src, Arc.dst, rank]; omega
  | c => simp [Arc.src, Arc.dst, rank]; omega
  | x => simp [Arc.src, Arc.dst, rank]; omega
  | z i => simp [Arc.src, Arc.dst, rank]; omega

theorem directed_rank_increases {u v : Vertex k} (h : Directed u v) :
    rank u < rank v := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact arc_rank_increases e

inductive Reach {V : Type*} (R : V → V → Prop) : V → V → Prop
  | refl (v) : Reach R v v
  | tail {u v w} : Reach R u v → R v w → Reach R u w

namespace Reach

theorem single {V : Type*} {R : V → V → Prop} {u v : V} (h : R u v) :
    Reach R u v := .tail (.refl u) h

theorem trans {V : Type*} {R : V → V → Prop} {u v w : V}
    (h : Reach R u v) (g : Reach R v w) : Reach R u w := by
  induction g with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

theorem symm {V : Type*} {R : V → V → Prop}
    (hs : ∀ u v, R u v → R v u) {u v : V} (h : Reach R u v) :
    Reach R v u := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact (single (hs _ _ e)).trans ih

theorem lift {V : Type*} {R S : V → V → Prop}
    (hRS : ∀ u v, R u v → Reach S u v) {u v : V}
    (h : Reach R u v) : Reach S u v := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact ih.trans (hRS _ _ e)

theorem rank_le {V : Type*} {R : V → V → Prop} (f : V → ℕ)
    (hf : ∀ u v, R u v → f u < f v) {u v : V} (h : Reach R u v) :
    f u ≤ f v := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (Nat.le_of_lt (hf _ _ e))

end Reach

theorem no_directed_return (e : Arc k) : ¬Reach Directed e.dst e.src := by
  intro h
  have hle := Reach.rank_le rank (fun _ _ h => directed_rank_increases h) h
  exact (Nat.not_le_of_lt (arc_rank_increases e)) hle

theorem coreAdj_symm (u v : Vertex k) : CoreAdj u v → CoreAdj v u := by
  rintro ⟨e, h | h⟩
  · exact ⟨e, Or.inr h⟩
  · exact ⟨e, Or.inl h⟩

theorem deletedCoreAdj_symm (bad : CoreArc k) (u v : Vertex k) :
    DeletedCoreAdj bad u v → DeletedCoreAdj bad v u := by
  rintro ⟨e, he, h | h⟩
  · exact ⟨e, he, Or.inr h⟩
  · exact ⟨e, he, Or.inl h⟩

theorem core_arc_forward (e : CoreArc k) : CoreAdj e.src e.dst :=
  ⟨e, Or.inl ⟨rfl, rfl⟩⟩

theorem core_arc_backward (e : CoreArc k) : CoreAdj e.dst e.src :=
  ⟨e, Or.inr ⟨rfl, rfl⟩⟩

theorem root_reachable (i : Fin (k+1)) :
    Reach CoreAdj (Vertex.root 0) (Vertex.root i) := by
  refine Fin.induction ?_ ?_ i
  · exact .refl _
  · intro j ih
    exact .tail ih (core_arc_backward (.up j))

theorem hybrid_reachable (i : Fin (k+1)) :
    Reach CoreAdj (Vertex.root 0) (Vertex.hybrid i) := by
  refine Fin.induction ?_ ?_ i
  · exact .tail (.single (core_arc_forward .rc)) (core_arc_forward .ch)
  · intro j ih
    exact .tail ih (core_arc_forward (.chain j))

theorem core_reachable (v : Vertex k) (hv : IsCore v) :
    Reach CoreAdj (Vertex.root 0) v := by
  cases v with
  | root i => exact root_reachable i
  | hybrid i => exact hybrid_reachable i
  | side i => exact .tail (root_reachable i.succ) (core_arc_forward (.side i))
  | u => exact .single (core_arc_forward .ru)
  | aNode => exact .tail (.single (core_arc_forward .ru)) (core_arc_forward .ua)
  | cNode => exact .single (core_arc_forward .rc)
  | a => exact False.elim hv
  | b => exact False.elim hv
  | c => exact False.elim hv
  | x => exact False.elim hv
  | z i => exact False.elim hv

theorem core_connected (u v : Vertex k) (hu : IsCore u) (hv : IsCore v) :
    Reach CoreAdj u v :=
  (Reach.symm coreAdj_symm (core_reachable u hu)).trans (core_reachable v hv)

/- An elementary cut proof for each added ear.  A colour is arbitrary; hence the
following is a graph theorem, not a numerical or sampled check. -/
theorem spine_equal (colour : Vertex k → Bool) (n : ℕ) (hn : n ≤ k)
    (h : ∀ e : CoreArc k, e.stage ≤ n → colour e.src = colour e.dst) :
    colour (.root ⟨n, by omega⟩) = colour (.hybrid ⟨n, by omega⟩) := by
  revert hn h
  induction n with
  | zero =>
    intro hn h
    exact (h .rc (by simp [CoreArc.stage])).trans (h .ch (by simp [CoreArc.stage]))
  | succ n ih =>
    intro hn h
    let i : Fin k := ⟨n, by omega⟩
    have old := ih (by omega) (fun e he => h e (by omega))
    have left := h (.up i) (by simp [CoreArc.stage, i])
    have right := h (.chain i) (by simp [CoreArc.stage, i])
    simpa [CoreArc.src, CoreArc.dst, i] using left.trans (old.trans right)

theorem old_spine_equal (bad : CoreArc k) (i : Fin k)
    (hs : bad.stage = i.val+1) (colour : Vertex k → Bool)
    (h : ∀ e : CoreArc k, e ≠ bad → colour e.src = colour e.dst) :
    colour (.root i.castSucc) = colour (.hybrid i.castSucc) := by
  have hh : ∀ e : CoreArc k, e.stage ≤ i.val → colour e.src = colour e.dst := by
    intro e he
    apply h e
    intro heq
    have heq' := congrArg CoreArc.stage heq
    omega
  simpa using spine_equal colour i.val (by omega) hh

theorem no_single_core_cut (bad : CoreArc k) (colour : Vertex k → Bool)
    (h : ∀ e : CoreArc k, e ≠ bad → colour e.src = colour e.dst) :
    colour bad.src = colour bad.dst := by
  cases bad with
  | ru =>
    exact (h .rc (by decide)).trans ((h .ch (by decide)).trans
      ((h .ah (by decide)).symm.trans (h .ua (by decide)).symm))
  | rc =>
    exact (h .ru (by decide)).trans ((h .ua (by decide)).trans
      ((h .ah (by decide)).trans (h .ch (by decide)).symm))
  | ua =>
    exact (h .ru (by decide)).symm.trans ((h .rc (by decide)).trans
      ((h .ch (by decide)).trans (h .ah (by decide)).symm))
  | ah =>
    exact (h .ua (by decide)).symm.trans ((h .ru (by decide)).symm.trans
      ((h .rc (by decide)).trans (h .ch (by decide))))
  | ch =>
    exact (h .rc (by decide)).symm.trans ((h .ru (by decide)).trans
      ((h .ua (by decide)).trans (h .ah (by decide))))
  | up i =>
    have old := old_spine_equal (.up i) i rfl colour h
    exact (h (.side i) (by simp)).trans ((h (.down i) (by simp)).trans
      ((h (.chain i) (by simp)).symm.trans old.symm))
  | side i =>
    have old := old_spine_equal (.side i) i rfl colour h
    exact (h (.up i) (by simp)).trans (old.trans
      ((h (.chain i) (by simp)).trans (h (.down i) (by simp)).symm))
  | down i =>
    have old := old_spine_equal (.down i) i rfl colour h
    exact (h (.side i) (by simp)).symm.trans ((h (.up i) (by simp)).trans
      (old.trans (h (.chain i) (by simp))))
  | chain i =>
    have old := old_spine_equal (.chain i) i rfl colour h
    exact old.symm.trans ((h (.up i) (by simp)).symm.trans
      ((h (.side i) (by simp)).trans (h (.down i) (by simp))))

theorem reach_of_no_separating_colour {V : Type*} (R : V → V → Prop)
    (hs : ∀ u v, R u v → R v u) (a b : V)
    (h : ∀ colour : V → Bool,
      (∀ u v, R u v → colour u = colour v) → colour a = colour b) :
    Reach R a b := by
  classical
  by_contra hab
  let colour : V → Bool := fun v => decide (Reach R a v)
  have mono : ∀ u v, R u v → colour u = colour v := by
    intro u v huv
    by_cases hu : Reach R a u
    · have hv : Reach R a v := .tail hu huv
      simp [colour, hu, hv]
    · have hv : ¬Reach R a v := by
        intro hv
        exact hu (.tail hv (hs _ _ huv))
      simp [colour, hu, hv]
  have haa : Reach R a a := .refl a
  have contra := h colour mono
  simpa [colour, haa, hab] using contra

theorem core_arc_has_alternate_path (bad : CoreArc k) :
    Reach (DeletedCoreAdj bad) bad.src bad.dst := by
  apply reach_of_no_separating_colour _ (deletedCoreAdj_symm bad)
  intro colour hcolour
  apply no_single_core_cut bad colour
  intro e he
  exact hcolour e.src e.dst ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

theorem core_step_after_deletion (bad : CoreArc k) (u v : Vertex k)
    (h : CoreAdj u v) : Reach (DeletedCoreAdj bad) u v := by
  obtain ⟨e, he⟩ := h
  by_cases hb : e = bad
  · subst e
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact core_arc_has_alternate_path bad
    · exact Reach.symm (deletedCoreAdj_symm bad) (core_arc_has_alternate_path bad)
  · exact .single ⟨e, hb, he⟩

theorem core_connected_after_deletion (bad : CoreArc k) (u v : Vertex k)
    (hu : IsCore u) (hv : IsCore v) :
    Reach (DeletedCoreAdj bad) u v :=
  Reach.lift (core_step_after_deletion bad) (core_connected u v hu hv)

theorem core_to_full {u v : Vertex k} (h : CoreAdj u v) : Adj u v := by
  obtain ⟨e, he⟩ := h
  exact ⟨.core e, he⟩

theorem full_core_reachable (v : Vertex k) (hv : IsCore v) :
    Reach Adj (Vertex.root 0) v :=
  Reach.lift (fun _ _ h => .single (core_to_full h)) (core_reachable v hv)

theorem all_vertices_reachable (v : Vertex k) :
    Reach Adj (Vertex.root 0) v := by
  cases v with
  | root i => exact full_core_reachable _ trivial
  | hybrid i => exact full_core_reachable _ trivial
  | side i => exact full_core_reachable _ trivial
  | u => exact full_core_reachable _ trivial
  | aNode => exact full_core_reachable _ trivial
  | cNode => exact full_core_reachable _ trivial
  | a => exact .tail (full_core_reachable .aNode trivial)
      ⟨.a, Or.inl ⟨rfl, rfl⟩⟩
  | b => exact .tail (full_core_reachable .u trivial)
      ⟨.b, Or.inl ⟨rfl, rfl⟩⟩
  | c => exact .tail (full_core_reachable .cNode trivial)
      ⟨.c, Or.inl ⟨rfl, rfl⟩⟩
  | x => exact .tail (full_core_reachable (.hybrid (Fin.last k)) trivial)
      ⟨.x, Or.inl ⟨rfl, rfl⟩⟩
  | z i => exact .tail (full_core_reachable (.side i) trivial)
      ⟨.z i, Or.inl ⟨rfl, rfl⟩⟩

/- These explicit equivalences count *actual vertices and arcs*, including the
pendant arcs.  The cyclomatic number is therefore k+1, not an assumed label. -/
def vertexCode : Vertex k ≃
    (Fin 7 ⊕ (Fin (k+1) ⊕ (Fin (k+1) ⊕ (Fin k ⊕ Fin k)))) where
  toFun
    | .u => .inl 0
    | .aNode => .inl 1
    | .cNode => .inl 2
    | .a => .inl 3
    | .b => .inl 4
    | .c => .inl 5
    | .x => .inl 6
    | .root i => .inr (.inl i)
    | .hybrid i => .inr (.inr (.inl i))
    | .side i => .inr (.inr (.inr (.inl i)))
    | .z i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl i => match i with
      | 0 => .u | 1 => .aNode | 2 => .cNode | 3 => .a
      | 4 => .b | 5 => .c | 6 => .x
    | .inr (.inl i) => .root i
    | .inr (.inr (.inl i)) => .hybrid i
    | .inr (.inr (.inr (.inl i))) => .side i
    | .inr (.inr (.inr (.inr i))) => .z i
  left_inv v := by cases v <;> rfl
  right_inv c := by
    rcases c with i | i | i | i | i
    · fin_cases i <;> rfl
    all_goals rfl

def coreArcCode : CoreArc k ≃ (Fin 5 ⊕ (Fin 4 × Fin k)) where
  toFun
    | .ru => .inl 0 | .rc => .inl 1 | .ua => .inl 2
    | .ah => .inl 3 | .ch => .inl 4
    | .up i => .inr (0,i) | .side i => .inr (1,i)
    | .down i => .inr (2,i) | .chain i => .inr (3,i)
  invFun
    | .inl i => match i with
      | 0 => .ru | 1 => .rc | 2 => .ua | 3 => .ah | 4 => .ch
    | .inr (i,j) => match i with
      | 0 => .up j | 1 => .side j | 2 => .down j | 3 => .chain j
  left_inv e := by cases e <;> rfl
  right_inv c := by
    rcases c with i | ⟨i,j⟩ <;> fin_cases i <;> rfl

def arcCode : Arc k ≃ (CoreArc k ⊕ (Fin 4 ⊕ Fin k)) where
  toFun
    | .core e => .inl e
    | .a => .inr (.inl 0) | .b => .inr (.inl 1)
    | .c => .inr (.inl 2) | .x => .inr (.inl 3)
    | .z i => .inr (.inr i)
  invFun
    | .inl e => .core e
    | .inr (.inl i) => match i with
      | 0 => .a | 1 => .b | 2 => .c | 3 => .x
    | .inr (.inr i) => .z i
  left_inv e := by cases e <;> rfl
  right_inv c := by
    rcases c with e | i | i
    · rfl
    · fin_cases i <;> rfl
    · rfl

theorem vertex_count : Fintype.card (Vertex k) = 4*k+9 := by
  rw [Fintype.card_congr (vertexCode (k:=k))]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem core_arc_count : Fintype.card (CoreArc k) = 4*k+5 := by
  rw [Fintype.card_congr (coreArcCode (k:=k))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem arc_count : Fintype.card (Arc k) = 5*k+9 := by
  rw [Fintype.card_congr (arcCode (k:=k))]
  simp only [Fintype.card_sum, Fintype.card_fin, core_arc_count]
  omega

theorem cyclomatic_count :
    Fintype.card (Arc k) + 1 - Fintype.card (Vertex k) = k+1 := by
  rw [arc_count, vertex_count]
  omega


 theorem core_arc_endpoints_injective :
    Function.Injective (fun e : CoreArc k => (e.src,e.dst)) := by
  intro e f h
  have hs := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  cases e <;> cases f <;> simp_all [CoreArc.src, CoreArc.dst]

 theorem arc_endpoints_injective :
    Function.Injective (fun e : Arc k => (e.src,e.dst)) := by
  intro e f h
  have hs := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  cases e with
  | core e =>
    cases f with
    | core f =>
      exact congrArg Arc.core (core_arc_endpoints_injective (by simpa [Arc.src, Arc.dst] using h))
    | a  =>
      cases e <;> simp_all [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
    | b  =>
      cases e <;> simp_all [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
    | c  =>
      cases e <;> simp_all [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
    | x  =>
      cases e <;> simp_all [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
    | z j =>
      cases e <;> simp_all [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    cases f with
    | core f =>
      cases f <;> simp_all [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
    | a  =>
      simp_all [Arc.src, Arc.dst]
    | b  =>
      simp_all [Arc.src, Arc.dst]
    | c  =>
      simp_all [Arc.src, Arc.dst]
    | x  =>
      simp_all [Arc.src, Arc.dst]
    | z j =>
      simp_all [Arc.src, Arc.dst]
  | b  =>
    cases f with
    | core f =>
      cases f <;> simp_all [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
    | a  =>
      simp_all [Arc.src, Arc.dst]
    | b  =>
      simp_all [Arc.src, Arc.dst]
    | c  =>
      simp_all [Arc.src, Arc.dst]
    | x  =>
      simp_all [Arc.src, Arc.dst]
    | z j =>
      simp_all [Arc.src, Arc.dst]
  | c  =>
    cases f with
    | core f =>
      cases f <;> simp_all [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
    | a  =>
      simp_all [Arc.src, Arc.dst]
    | b  =>
      simp_all [Arc.src, Arc.dst]
    | c  =>
      simp_all [Arc.src, Arc.dst]
    | x  =>
      simp_all [Arc.src, Arc.dst]
    | z j =>
      simp_all [Arc.src, Arc.dst]
  | x  =>
    cases f with
    | core f =>
      cases f <;> simp_all [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
    | a  =>
      simp_all [Arc.src, Arc.dst]
    | b  =>
      simp_all [Arc.src, Arc.dst]
    | c  =>
      simp_all [Arc.src, Arc.dst]
    | x  =>
      simp_all [Arc.src, Arc.dst]
    | z j =>
      simp_all [Arc.src, Arc.dst]
  | z i =>
    cases f with
    | core f =>
      cases f <;> simp_all [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
    | a  =>
      simp_all [Arc.src, Arc.dst]
    | b  =>
      simp_all [Arc.src, Arc.dst]
    | c  =>
      simp_all [Arc.src, Arc.dst]
    | x  =>
      simp_all [Arc.src, Arc.dst]
    | z j =>
      simp_all [Arc.src, Arc.dst]

 theorem arcs_ne_opposite (e f : Arc k) :
    ¬(e.src = f.dst ∧ e.dst = f.src) := by
  rintro ⟨hs, ht⟩
  have he := arc_rank_increases e
  have hf := arc_rank_increases f
  rw [hs, ht] at he
  omega

 def incoming (v : Vertex k) : Finset (Arc k) :=
  Finset.univ.filter (fun e => e.dst = v)

 def outgoing (v : Vertex k) : Finset (Arc k) :=
  Finset.univ.filter (fun e => e.src = v)

 theorem in_u : incoming (k:=k) .u = {.core .ru} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_aNode : incoming (k:=k) .aNode = {.core .ua} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_cNode : incoming (k:=k) .cNode = {.core .rc} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_a : incoming (k:=k) .a = {.a} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_b : incoming (k:=k) .b = {.b} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_c : incoming (k:=k) .c = {.c} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_x : incoming (k:=k) .x = {.x} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_z (i : Fin k) : incoming (k:=k) (.z i) = {.z i} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_side (i : Fin k) : incoming (k:=k) (.side i) = {.core (.side i)} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_hybrid_zero : incoming (k:=k) (.hybrid 0) = {.core .ah, .core .ch} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_hybrid_succ (i : Fin k) : incoming (k:=k) (.hybrid i.succ) = {.core (.down i), .core (.chain i)} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_root_castSucc (i : Fin k) : incoming (k:=k) (.root i.castSucc) = {.core (.up i)} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem in_root_last : incoming (k:=k) (.root (Fin.last k)) = ∅ := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [incoming, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_u : outgoing (k:=k) .u = {.core .ua, .b} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_aNode : outgoing (k:=k) .aNode = {.core .ah, .a} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_cNode : outgoing (k:=k) .cNode = {.core .ch, .c} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_a : outgoing (k:=k) .a = ∅ := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_b : outgoing (k:=k) .b = ∅ := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_c : outgoing (k:=k) .c = ∅ := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_x : outgoing (k:=k) .x = ∅ := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_z (i : Fin k) : outgoing (k:=k) (.z i) = ∅ := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_side (i : Fin k) : outgoing (k:=k) (.side i) = {.core (.down i), .z i} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_root_zero : outgoing (k:=k) (.root 0) = {.core .ru, .core .rc} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_root_succ (i : Fin k) : outgoing (k:=k) (.root i.succ) = {.core (.up i), .core (.side i)} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_hybrid_castSucc (i : Fin k) : outgoing (k:=k) (.hybrid i.castSucc) = {.core (.chain i)} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]

 theorem out_hybrid_last : outgoing (k:=k) (.hybrid (Fin.last k)) = {.x} := by
  ext e
  cases e with
  | core e =>
    cases e <;> simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | a  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | b  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | c  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | x  =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]
  | z j =>
    simp [outgoing, Arc.src, Arc.dst, CoreArc.src, CoreArc.dst]


 theorem sources_are_core (e : Arc k) : IsCore e.src := by
  cases e with
  | core e => cases e <;> trivial
  | a => trivial
  | b => trivial
  | c => trivial
  | x => trivial
  | z i => trivial

 theorem core_not_leaf (v : Vertex k) (h : IsCore v) : ¬IsLeaf v := by
  cases v <;> simp_all [IsCore, IsLeaf]

 def IsPendant : Arc k → Prop
  | .core _ => False
  | _ => True

 theorem pendant_target_is_leaf (e : Arc k) (he : IsPendant e) : IsLeaf e.dst := by
  cases e with
  | core f => exact False.elim he
  | a => trivial
  | b => trivial
  | c => trivial
  | x => trivial
  | z i => trivial

 theorem pendant_target_unique (e f : Arc k) (he : IsPendant e)
    (h : f.dst = e.dst) : f = e := by
  cases e with
  | core e => exact False.elim he
  | a  =>
    cases f with
    | core f => cases f <;> simp_all [Arc.dst, CoreArc.dst]
    | a  => simp_all [Arc.dst]
    | b  => simp_all [Arc.dst]
    | c  => simp_all [Arc.dst]
    | x  => simp_all [Arc.dst]
    | z j => simp_all [Arc.dst]
  | b  =>
    cases f with
    | core f => cases f <;> simp_all [Arc.dst, CoreArc.dst]
    | a  => simp_all [Arc.dst]
    | b  => simp_all [Arc.dst]
    | c  => simp_all [Arc.dst]
    | x  => simp_all [Arc.dst]
    | z j => simp_all [Arc.dst]
  | c  =>
    cases f with
    | core f => cases f <;> simp_all [Arc.dst, CoreArc.dst]
    | a  => simp_all [Arc.dst]
    | b  => simp_all [Arc.dst]
    | c  => simp_all [Arc.dst]
    | x  => simp_all [Arc.dst]
    | z j => simp_all [Arc.dst]
  | x  =>
    cases f with
    | core f => cases f <;> simp_all [Arc.dst, CoreArc.dst]
    | a  => simp_all [Arc.dst]
    | b  => simp_all [Arc.dst]
    | c  => simp_all [Arc.dst]
    | x  => simp_all [Arc.dst]
    | z j => simp_all [Arc.dst]
  | z i =>
    cases f with
    | core f => cases f <;> simp_all [Arc.dst, CoreArc.dst]
    | a  => simp_all [Arc.dst]
    | b  => simp_all [Arc.dst]
    | c  => simp_all [Arc.dst]
    | x  => simp_all [Arc.dst]
    | z j => simp_all [Arc.dst]

 def DeletedAdj (bad : Arc k) (u v : Vertex k) : Prop :=
  ∃ e : Arc k, e ≠ bad ∧
    ((e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u))

 theorem reach_preserves_colour {V : Type*} {R : V → V → Prop}
    (colour : V → Bool) (hc : ∀ u v, R u v → colour u = colour v)
    {u v : V} (h : Reach R u v) : colour u = colour v := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (hc _ _ e)

 theorem pendant_arc_is_bridge (e : Arc k) (he : IsPendant e) :
    ¬Reach (DeletedAdj e) e.src e.dst := by
  classical
  let colour : Vertex k → Bool := fun v => decide (v = e.dst)
  have hsrc (f : Arc k) : f.src ≠ e.dst := by
    intro h
    have hc := sources_are_core f
    rw [h] at hc
    exact core_not_leaf _ hc (pendant_target_is_leaf e he)
  have hmono : ∀ u v, DeletedAdj e u v → colour u = colour v := by
    rintro u v ⟨f, hf, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h
      have hdst : f.dst ≠ e.dst := fun hh => hf (pendant_target_unique e f he hh)
      simp [colour, hsrc f, hdst]
    · obtain ⟨rfl, rfl⟩ := h
      have hdst : f.dst ≠ e.dst := fun hh => hf (pendant_target_unique e f he hh)
      simp [colour, hsrc f, hdst]
  intro path
  have impossible := reach_preserves_colour colour hmono path
  simpa [colour, hsrc e] using impossible

 theorem core_not_bridge_full (e : CoreArc k) :
    Reach (DeletedAdj (.core e)) e.src e.dst := by
  apply Reach.lift (R:=DeletedCoreAdj e) _ (core_arc_has_alternate_path e)
  rintro u v ⟨f, hf, h⟩
  exact .single ⟨.core f, by simpa using hf, h⟩

 theorem bridge_iff_pendant (e : Arc k) :
    (¬Reach (DeletedAdj e) e.src e.dst) ↔ IsPendant e := by
  cases e with
  | core f =>
    simp only [IsPendant, iff_false, not_not]
    exact core_not_bridge_full f
  | a => exact ⟨fun _ => trivial, pendant_arc_is_bridge .a⟩
  | b => exact ⟨fun _ => trivial, pendant_arc_is_bridge .b⟩
  | c => exact ⟨fun _ => trivial, pendant_arc_is_bridge .c⟩
  | x => exact ⟨fun _ => trivial, pendant_arc_is_bridge .x⟩
  | z i => exact ⟨fun _ => trivial, pendant_arc_is_bridge (.z i)⟩

 def Leaf (k : ℕ) := Fin 4 ⊕ Fin k

 def leafVertex : Leaf k → Vertex k
  | .inl i => match i with
    | 0 => .a | 1 => .b | 2 => .c | 3 => .x
  | .inr i => .z i

 theorem leaf_count : Fintype.card (Leaf k) = k+4 := by
  simp [Leaf, Fintype.card_sum]
  omega

 theorem leafVertex_injective : Function.Injective (leafVertex (k:=k)) := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j
  · fin_cases i <;> fin_cases j <;> simp_all [leafVertex]
  · fin_cases i <;> simp_all [leafVertex]
  · fin_cases j <;> simp_all [leafVertex]
  · simpa [leafVertex] using h

 theorem isLeaf_iff (v : Vertex k) :
    IsLeaf v ↔ ∃ x : Leaf k, leafVertex x = v := by
  constructor
  · intro hv
    cases v with
    | a => exact ⟨.inl 0, rfl⟩
    | b => exact ⟨.inl 1, rfl⟩
    | c => exact ⟨.inl 2, rfl⟩
    | x => exact ⟨.inl 3, rfl⟩
    | z i => exact ⟨.inr i, rfl⟩
    | _ => exact False.elim hv
  · rintro ⟨x, rfl⟩
    rcases x with i | i
    · fin_cases i <;> trivial
    · trivial

 /-- Literal incoming arc retained by the switch at hybrid i. True means
 continue down the ladder in backward ancestry, ultimately toward A. -/
 def selectedParentArc (bits : Fin (k+1) → Bool) (i : Fin (k+1)) : Arc k :=
  Fin.cases (if bits 0 then .core .ah else .core .ch)
    (fun j => if bits j.succ then .core (.chain j) else .core (.down j)) i

 theorem selectedParentArc_target (bits : Fin (k+1) → Bool) (i : Fin (k+1)) :
    (selectedParentArc bits i).dst = .hybrid i := by
  refine Fin.cases ?_ ?_ i
  · cases hb : bits 0 <;> simp [selectedParentArc, hb, Arc.dst, CoreArc.dst]
  · intro j
    cases hb : bits j.succ <;> simp [selectedParentArc, hb, Arc.dst, CoreArc.dst]

 theorem selectedParentArc_zero (bits : Fin (k+1) → Bool) :
    (selectedParentArc bits 0).src =
      if bits 0 then Vertex.aNode else Vertex.cNode := by
  cases hb : bits 0 <;> simp [selectedParentArc, hb, Arc.src, CoreArc.src]

 theorem selectedParentArc_succ (bits : Fin (k+1) → Bool) (i : Fin k) :
    (selectedParentArc bits i.succ).src =
      if bits i.succ then Vertex.hybrid i.castSucc else Vertex.side i := by
  cases hb : bits i.succ <;> simp [selectedParentArc, hb, Arc.src, CoreArc.src]

 /-- Integer chronological ages realizing the same graph without simultaneous
 ancestor/descendant events. Population sizes may vary between edges. -/
 def clockAge : Vertex k → ℕ
  | .root i => k+5+i.val
  | .u => k+4
  | .aNode | .cNode | .side _ => k+3
  | .hybrid i => k+2-i.val
  | _ => 0

 theorem arc_clock_decreases (e : Arc k) : clockAge e.dst < clockAge e.src := by
  cases e with
  | core e =>
    cases e <;> simp [Arc.src, Arc.dst, CoreArc.src, CoreArc.dst, clockAge] <;> omega
  | a => simp [Arc.src, Arc.dst, clockAge]
  | b => simp [Arc.src, Arc.dst, clockAge]
  | c => simp [Arc.src, Arc.dst, clockAge]
  | x => simp [Arc.src, Arc.dst, clockAge] <;> omega
  | z i => simp [Arc.src, Arc.dst, clockAge]

 theorem root_clock_age : clockAge (Vertex.root (Fin.last k)) = 2*k+5 := by
  simp [clockAge] <;> omega

 theorem all_clock_ages_bounded (v : Vertex k) : clockAge v ≤ 2*k+5 := by
  cases v <;> simp [clockAge] <;> omega

 theorem leaf_clock_age (v : Vertex k) (hv : IsLeaf v) : clockAge v = 0 := by
  cases v <;> simp_all [IsLeaf, clockAge]

 /-- Coalescent lengths are tau times these positive integer units. -/
 def Arc.coalescentUnits : Arc k → ℕ
  | .b => 2
  | _ => 1

 theorem arc_coalescentUnits_pos (e : Arc k) : 0 < e.coalescentUnits := by
  cases e <;> decide

 theorem baseline_path_lengths_equal :
    (Arc.core (CoreArc.ua (k:=k))).coalescentUnits +
      (Arc.a (k:=k)).coalescentUnits = (Arc.b (k:=k)).coalescentUnits := by
  rfl

end RareRoute.Graph
