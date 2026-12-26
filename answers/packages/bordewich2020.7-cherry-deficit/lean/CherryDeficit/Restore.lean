module
public import CherryDeficit.Select
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree

def stringTree (g : ℕ → Tree) (u : ℕ) (s : List ℕ) :=
  s.foldr (fun v t => fork t (g v)) (leaf u)

def replay (D : Diagram) (f : ℕ → Edge) (k : ℕ) (t : Tree) :=
  let u := anchor D.order t
  stringTree (treeOf D f k) u (row D.order t u)

def reconstruction (D : Diagram) (f : ℕ → Edge) (t : Tree) :=
  labels t ⊆ D.order → (labels t).Nodup →
    (∀ v ∈ labels t, v ≠ anchor D.order t → retained D f v = row D.order t v) →
    ∀ k, D.order.length ≤ D.order.idxOf (anchor D.order t) + k + 1 → Iso (replay D f k t) t

variable {a b t : Tree} {o : List ℕ} {D : Diagram} {X : Finset ℕ} {f : ℕ → Edge}

theorem unfold_tree (D : Diagram) (f : ℕ → Edge) (k u : ℕ) :
    treeOf D f (k+1) u = stringTree (treeOf D f k) u (retained D f u) := by
  rw [treeOf,retained,stringTree]
  induction (D.slots u).zipIdx with
  | nil => rfl
  | cons p s ih =>
    by_cases h : f p.1 = (u,p.2) <;> simp [live,h,ih]

theorem glue (ha : reconstruction D f a) (hb : reconstruction D f b)
    (ma : labels a ⊆ D.order) (mb : labels b ⊆ D.order)
    (na : (labels a).Nodup) (nb : (labels b).Nodup)
    (lt : D.order.idxOf (anchor D.order a) < D.order.idxOf (anchor D.order b))
    (occ : ∀ v ∈ labels a, v ≠ anchor D.order a → retained D f v = row D.order a v)
    (side : ∀ v ∈ labels b, retained D f v = row D.order b v)
    (k) (bd : D.order.length ≤ D.order.idxOf (anchor D.order a) + k + 1) :
    Iso (replay D f k a) a ∧ Iso (treeOf D f k (anchor D.order b)) b := by
  refine ⟨ha ma na occ _ bd,?_⟩
  have := idxOf_lt_length_iff.mpr (mb (anchor_mem D.order b))
  cases k with
  | zero => omega
  | succ k =>
    rw [unfold_tree,side _ (anchor_mem ..)]
    exact hb mb nb (fun v h _ => side v h) k (by omega)

theorem reassemble (D : Diagram) (f : ℕ → Edge) (t : Tree) : reconstruction D f t := by
  induction t with
  | leaf x =>
    intro _ _ _ k _
    exact .leaf x
  | fork a b ha hb =>
    intro m n e k bd
    have ma : labels a ⊆ D.order := fun _ h => m (mem_append_left _ h)
    have mb : labels b ⊆ D.order := fun _ h => m (mem_append_right _ h)
    obtain ⟨na,nb,d⟩ := nodup_append.mp n
    have x := anchor_mem D.order a
    have y := anchor_mem D.order b
    have missA (v) (h : v ∈ labels b) : row D.order a v = [] :=
      row_absent (fun h' => d v h' v h rfl) _
    have missB (v) (h : v ∈ labels a) : row D.order b v = [] :=
      row_absent (fun h' => d v h v h' rfl) _
    rcases fork_lt m n with p|p
    · rw [anchor_lt p] at e bd
      have l (v) (h : v ∈ labels a) (ne : v ≠ anchor D.order a) :
          retained D f v = row D.order a v := by
        rw [e v (mem_append_left _ h) ne,row_lt p,missB _ h]
        simp [Ne.symm ne]
      have r (v) (h : v ∈ labels b) : retained D f v = row D.order b v := by
        have ne := d _ x v h
        rw [e v (mem_append_right _ h) ne.symm,row_lt p,missA _ h];simp [ne]
      obtain ⟨ia,ib⟩ := glue ha hb ma mb na nb p l r k bd
      unfold replay
      simp only [anchor_lt p,row_lt p,ite_true,missB _ x,append_nil,singleton_append]
      exact .fork ia ib
    have ab : anchor D.order (fork a b) = anchor D.order b := by simp [anchor,p.not_ge]
    rw [ab] at e bd
    have z (v) : row D.order (fork a b) v =
        (if anchor D.order b = v then [anchor D.order a] else []) ++
          row D.order a v ++ row D.order b v := by
      rw [row_fork];simp [arc,p.not_gt]
    have r (v) (h : v ∈ labels b) (ne : v ≠ anchor D.order b) :
        retained D f v = row D.order b v := by
      rw [e v (mem_append_right _ h) ne,z,missA _ h];simp [Ne.symm ne]
    have l (v) (h : v ∈ labels a) : retained D f v = row D.order a v := by
      have ne := d v h _ y
      rw [e v (mem_append_left _ h) ne,z,missB _ h];simp [Ne.symm ne]
    obtain ⟨ib,ia⟩ := glue hb ha mb ma nb na p r l k bd
    unfold replay
    simp only [ab,z,ite_true,missA _ y,append_nil,singleton_append]
    exact .swap ib ia

theorem anchor_root (h : Valid X D) (ht : On X t) : D.order.head? = some (anchor D.order t) := by
  have lab := order_labels h ht
  have m := lab (anchor_mem D.order t)
  cases e : D.order with
  | nil => simp [e] at m
  | cons u s =>
    have z : u ∈ D.order := by simp [e]
    have q : u ∈ labels t := by rw [←mem_toFinset,ht.2];exact (valid_mem h).mp z
    have y := min_leaf D.order t q
    have eq := (idxOf_inj m).mp (show D.order.idxOf (anchor D.order t) = D.order.idxOf u by
      have : D.order.idxOf u = 0 := by rw [e];simp
      omega)
    rw [e] at eq
    rw [eq];rfl

theorem to_display (h : Valid X D) (ht : On X t) (ok : Matches D t) :
    DiagramDisplays D t := by
  obtain ⟨f,choice,rows⟩ := select_rows h ht ok
  have m := order_labels h ht
  refine ⟨_,anchor_root h ht,f,choice,?_⟩
  have nz : D.order ≠ [] := ne_nil_of_mem (m (anchor_mem D.order t))
  cases eq : D.order.length with
  | zero => exact (nz (length_eq_zero_iff.mp eq)).elim
  | succ k =>
    rw [unfold_tree,rows _ (m (anchor_mem ..))]
    exact reassemble D f t m ht.1 (fun _ a _ => rows _ (m a)) k (by omega)

end CherryDeficit
