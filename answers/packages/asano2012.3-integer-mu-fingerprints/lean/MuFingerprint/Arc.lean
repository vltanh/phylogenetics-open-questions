module

public import MuFingerprint.ArcDefs
public import MuFingerprint.Exact

@[expose] public section

namespace MuFingerprint

private lemma prior {X : Type*} {n : ℕ} (N : Network X n) (x y : Fin n)
    (e : y ∈ succs N x) : y.val < x.val := by
  induction N with
  | empty => exact Fin.elim0 x
  | @snoc n N a c ih =>
    refine Fin.lastCases ?_ (fun j => ?_) x e
    · intro h
      rw [succs,Fin.lastCases_last] at h
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp h
      exact z.isLt
    · intro h
      rw [succs,Fin.lastCases_castSucc] at h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
      exact ih j z hz

theorem vertex_step {X : Type*} {n : ℕ} (N : Network X n) (x z : Fin n) :
    nodeCount N x z = (if x = z then 1 else 0) + ∑ y ∈ succs N x, nodeCount N y z := by
  suffices ∀ k : ℕ, eval (indexed N) (fun a => if a = k then 1 else 0) x =
      (if x.val = k then (1 : ℕ) else 0) +
      ∑ y ∈ succs N x, eval (indexed N) (fun a => if a = k then 1 else 0) y by
    simpa only [nodeCount, Fin.ext_iff] using this z.val
  intro k
  clear z
  induction N with
  | empty => exact Fin.elim0 x
  | @snoc n N a c ih =>
    refine Fin.lastCases ?_ (fun j => ?_) x
    · simp [indexed, succs, seed, Finset.sum_map]
    · simpa [indexed, succs, Finset.sum_map] using ih j

theorem marked_at {X : Type*} [DecidableEq X] {n : ℕ} (N : Network X n)
    (x z : Fin n) (i : X) (mark : ∀ v, markAt N v = some i ↔ v = z) :
    pathCount N x i = nodeCount N x z := by
  have step (v : Fin n) : pathCount N v i = (if markAt N v = some i then 1 else 0) +
      ∑ y ∈ succs N v, pathCount N y i := by
    clear x z mark
    induction N with
    | empty => exact Fin.elim0 v
    | @snoc n N a c ih =>
      refine Fin.lastCases ?_ (fun j => ?_) v
      · simp [pathCount_new, succs,markAt, Finset.sum_map]
      · simpa [succs,markAt, Finset.sum_map] using ih j
  induction x using (measure Fin.val).wf.induction with
  | h x ih =>
    rw [step,vertex_step]
    simp only [mark]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun y hy => ih y (prior N x y hy))

theorem unique_parent {X : Type*} {n : ℕ} (N : Network X n) (r z : Fin n)
    (only : ∀ v, z ∈ succs N v ↔ v = r) (x : Fin n) :
    nodeCount N x z = nodeCount N x r + if x = z then 1 else 0 := by
  induction x using (measure Fin.val).wf.induction with
  | h x ih =>
    rw [vertex_step N x z,vertex_step N x r]
    have h := Finset.sum_congr (s₁ := succs N x) rfl fun y hy => ih y (prior N x y hy)
    rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [only]
    omega

private lemma suffix_chain {X : Type*} {n : ℕ} (N : Network X n) (r z : Fin n)
    (l : List (Fin n)) (h : Branch N r l z) : TailChain (nodeCount N) r l z := by
  induction l generalizing r with
  | nil => simpa only [Branch,TailChain] using h
  | cons y ys ih =>
    rw [Branch] at h
    rw [TailChain]
    refine ⟨fun x => ?_,ih _ h.2⟩
    by_cases he : x = y <;> simpa [he] using unique_parent N r y h.1 x

theorem row_form {X G : Type*} [DecidableEq X] (L : Layout X G) {n : ℕ}
    (N : Network X n) (A : Forest N L) (x : Fin n) : Profiled L (pathCount N x) := by
  have h : pathCount N x = fun i => nodeCount N x (A.leaf i) :=
    funext fun i => marked_at N x _ i (fun v => A.labelled v i)
  rw [h]
  exact forest_profile L (nodeCount N) A.root A.leaf A.tail
    (fun i => suffix_chain N _ _ _ (A.route i)) A.unique x (A.contiguous x)

theorem forest_distance {X G H : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    [DecidableEq G] [Fintype H] [DecidableEq H] (L : Layout X G) (R : Layout X H)
    {m n : ℕ} (N : Network X m) (N' : Network X n)
    (A : Forest N L) (B : Forest N' R) :
    distance (signatures L R N) (signatures L R N') = muDistance N N' :=
  exact_distance L R N N' (row_form L N A) (row_form R N' B)

end MuFingerprint
