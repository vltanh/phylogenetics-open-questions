module
public import RankToll
public import Subdivision
public import SerialDiamonds
@[expose] public section
namespace MultisetReconstruction
open NetworkDistances
variable {V W : Type}

def sameGraph : SimpleGraph (Fin 5) where
  -- Poles 0,1; long side 0,2,3,1; other sides 0,1 and 0,4,1.
  Adj a b := a≠b ∧ ((a,b)∈([(0,2),(2,3),(3,1),(0,1),(0,4),(4,1)] : List (Fin 5 × Fin 5)) ∨
    (b,a)∈([(0,2),(2,3),(3,1),(0,1),(0,4),(4,1)] : List (Fin 5 × Fin 5)))
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl
instance : DecidableRel sameGraph.Adj := by unfold sameGraph; infer_instance

def triangle : SimpleGraph (Fin 3) := ⊤
instance : DecidableRel triangle.Adj := by unfold triangle;infer_instance

theorem self_count {V : Type*} (G : SimpleGraph V) (x : V) : Nat.card (Paths G x x) = 1 := by
  let e : Paths G x x ≃ Unit :=
    { toFun := fun _=>()
      invFun := fun _=>⟨[],.nil x⟩
      right_inv := by intro z;cases z;rfl
      left_inv := by
        rintro ⟨l,p⟩
        have hl : l.length∈spectrum G x x := ⟨l,p,rfl⟩
        rw [spectrum_self] at hl
        have eq : l=[] := List.length_eq_zero_iff.mp hl
        subst l
        rfl }
  rw [Nat.card_congr e,Nat.card_unique]

theorem cycle_count : Nat.card (Paths triangle 0 1) = 2 := by
  rw [count_eq]; decide +kernel

theorem same_count : Nat.card (Paths sameGraph 2 3) = 3 := by
  rw [count_eq]; decide +kernel

theorem distinct_count : Nat.card (Paths LevelTwo.SerialDiamonds.diamond 0 1) = 4 := by
  rw [count_eq]; decide +kernel

theorem routeMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {s l t} (p : Route G s l t) : Route H (e s) (l.map e) (e t) := by
  induction p with
  | nil => exact .nil _
  | step edge _ fresh ih =>
    apply Route.step (e.map_rel_iff.mpr edge) ih
    simpa [List.mem_map,EmbeddingLike.apply_eq_iff_eq] using fresh

noncomputable def pathIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s t : V) :
    Paths G s t ≃ Paths H (e s) (e t) where
  toFun p := ⟨_,routeMap e p.property⟩
  invFun p := ⟨p.val.map e.symm,by simpa only [RelIso.symm_apply_apply] using routeMap e.symm p.property⟩
  left_inv p := by apply Subtype.ext; simp [List.map_map,Function.comp_def]
  right_inv p := by apply Subtype.ext; simp [List.map_map,Function.comp_def]

/-- Marked cycle and theta cores with arbitrary subdivisions and relabellings.
The marks are preserved at each subdivision. -/
inductive Primitive : {V : Type} → SimpleGraph V → V → V → Visit → Prop
  | junction {V : Type} (G : SimpleGraph V) (x : V) : Primitive G x x .junction
  | cycle : Primitive triangle 0 1 .cycle
  | sameSide : Primitive sameGraph 2 3 .sameSide
  | differentSides : Primitive LevelTwo.SerialDiamonds.diamond 0 1 .differentSides
  | subdivide {V : Type} {G : SimpleGraph V} [DecidableEq V] {s t k} (h : Primitive G s t k)
      (u v : V) (uv : G.Adj u v) : Primitive (subdivide G u v) (some s) (some t) k
  | rename {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {s t k} (h : Primitive G s t k) (e : G ≃g H) :
      Primitive H (e s) (e t) k

theorem primitive_count {V : Type} {G : SimpleGraph V} {s t k} (h : Primitive G s t k) :
    Nat.card (Paths G s t) = k.count := by
  induction h with
  | junction => exact self_count _ _
  | cycle => exact cycle_count
  | sameSide => exact same_count
  | differentSides => exact distinct_count
  | subdivide _ u v uv ih => exact (count_subdivide _ u v uv _ _).trans ih
  | rename _ e ih => exact (Nat.card_congr (pathIso e _ _)).symm.trans ih

noncomputable def leftEquiv (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (v : W) (s t : V) :
    Paths G s t ≃ Paths (bridge G H u v) (.inl s) (.inl t) := by
  let lift (p : Paths G s t) : Paths (bridge G H u v) (.inl s) (.inl t) :=
    ⟨_,embed_left p.property⟩
  apply Equiv.ofBijective lift
  refine ⟨?_,?_⟩
  · intro p q h
    apply Subtype.ext
    exact List.map_injective_iff.mpr Sum.inl_injective (congrArg Subtype.val h)
  · rintro ⟨l,p⟩
    obtain ⟨a,rfl,pa⟩ := inside_left p
    exact ⟨⟨a,pa⟩,rfl⟩

/-- Record the actual blocks visited by a pair of marked terminals in a tree
of attached pieces; unvisited subgraphs attached by a bridge may be arbitrary. -/
inductive Traversal : {V : Type} → SimpleGraph V → V → V → List Visit → Prop
  | singleton {V : Type} {G : SimpleGraph V} {s t k} (p : Primitive G s t k) : Traversal G s t [k]
  | concatenate {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {s u v t A B}
      (p : Traversal G s u A) (q : Traversal H v t B) :
      Traversal (bridge G H u v) (.inl s) (.inr t) (A++B)
  | attach {V W : Type} {G : SimpleGraph V} {s t L} (p : Traversal G s t L)
      (H : SimpleGraph W) (u : V) (v : W) :
      Traversal (bridge G H u v) (.inl s) (.inl t) L
  | rename {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {s t L} (p : Traversal G s t L) (e : G ≃g H) :
      Traversal H (e s) (e t) L

theorem traversal_count {V : Type} {G : SimpleGraph V} {s t L} (h : Traversal G s t L) :
    Nat.card (Paths G s t) = (L.map Visit.count).prod := by
  induction h with
  | singleton p => simpa using primitive_count p
  | concatenate _ _ left right => rw [counts_multiply,left,right,List.map_append,List.prod_append]
  | attach _ H u v ih => exact (Nat.card_congr (leftEquiv _ H u v _ _)).symm.trans ih
  | rename _ e ih => exact (Nat.card_congr (pathIso e _ _)).symm.trans ih

theorem literal_rank_metric {V : Type} {G : SimpleGraph V} {s t L} (h : Traversal G s t L) :
    rankValue (Nat.card (Paths G s t)) = (L.map Visit.rank).sum := by
  rw [traversal_count h,rankValue_path]

end MultisetReconstruction
