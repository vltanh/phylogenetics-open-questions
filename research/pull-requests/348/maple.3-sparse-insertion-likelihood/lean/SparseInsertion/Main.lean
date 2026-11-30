import SparseInsertion.Defs

/- Source-reviewed draft: not compiled in this task. -/
namespace SparseInsertion

variable {R : Type*} [CommSemiring R] {d : ℕ}

theorem compileNode_correct (b : Source R d) (kl : Transfer R d) (dl : Vec R d)
    (l : Result R d) (kr : Transfer R d) (dr : Vec R d) (r : Result R d) :
    (compileNode b kl dl l kr dr r).eval =
      mergeSummary b kl dl l.eval kr dr r.eval := by
  cases l <;> cases r <;>
    simp [compileNode, Result.eval, mergeSummary, Skeleton.eval, diagonal,
      LinearMap.comp_apply, add_assoc, add_comm, add_left_comm, mul_comm]

/-- Paper Theorem 1: full conditional vectors and full origin intensities agree. -/
theorem compile_correct (t : Tree R d) : t.compile.eval = t.eval := by
  induction t with
  | leaf b observation => cases observation <;> rfl
  | fork b kl dl l kr dr r hl hr =>
      simpa only [Tree.compile, Tree.eval, compileNode_correct, hl, hr]

theorem compileNode_tips (b : Source R d) (kl : Transfer R d) (dl : Vec R d)
    (l : Result R d) (kr : Transfer R d) (dr : Vec R d) (r : Result R d) :
    (compileNode b kl dl l kr dr r).tips = l.tips + r.tips := by
  cases l <;> cases r <;> simp [compileNode, Result.tips, Skeleton.tips]

theorem compile_tips (t : Tree R d) : t.compile.tips = t.support := by
  induction t with
  | leaf b observation => cases observation <;> rfl
  | fork b kl dl l kr dr r hl hr =>
      simpa only [Tree.compile, Tree.support, compileNode_tips, hl, hr]

theorem skeleton_tips_pos (s : Skeleton R d) : 0 < s.tips := by
  induction s with
  | tip x => simp [Skeleton.tips]
  | fork kl l kr r hl hr => simp only [Skeleton.tips]; omega

theorem skeleton_nodes (s : Skeleton R d) : s.nodes + 1 = 2 * s.tips := by
  induction s with
  | tip x => rfl
  | fork kl l kr r hl hr => simp only [Skeleton.nodes, Skeleton.tips]; omega

/-- Paper Theorem 2: exactly the usual 2k-1 virtual nodes for k>0. -/
theorem compile_nodes (t : Tree R d) (h : 0 < t.support) :
    t.compile.nodes + 1 = 2 * t.support := by
  have count := compile_tips t
  cases hc : t.compile with
  | vacant x a =>
      simp only [hc, Result.tips] at count
      omega
  | active p =>
      simp only [hc, Result.tips] at count
      simpa only [hc, Result.nodes, count] using skeleton_nodes p.shape

theorem compile_empty_nodes (t : Tree R d) (h : t.support = 0) :
    t.compile.nodes = 0 := by
  have count := compile_tips t
  cases hc : t.compile with
  | vacant x a => simp only [hc, Result.nodes]
  | active p =>
      simp only [hc, Result.tips, h] at count
      have positive := skeleton_tips_pos p.shape
      omega

/-- Paper Theorem 3(a): ordered path contraction, without inverses. -/
theorem pathTransfer_correct (ms : List (Transfer R d)) (x : Vec R d) :
    pathTransfer ms x = pathApply ms x := by
  induction ms with
  | nil => rfl
  | cons m rest ih => simpa [pathTransfer, pathApply] using congrArg m ih

/-- Paper Theorem 3(b): path chunks can be joined in top-to-bottom order. -/
theorem pathTransfer_append (xs ys : List (Transfer R d)) :
    pathTransfer (xs ++ ys) = (pathTransfer xs).comp (pathTransfer ys) := by
  induction xs with
  | nil => ext x; simp [pathTransfer]
  | cons m rest ih => ext x; simp [pathTransfer, ih]

/-- Paper Theorem 3(c): source transport includes, rather than discards, births. -/
theorem pushSource_correct (birth ancestor : Source R d) (m : Transfer R d)
    (x : Vec R d) :
    pushSource birth ancestor m x = birth x + ancestor (m x) := by
  rfl

/-- Paper Theorem 3(d): all ancestor births survive source transport exactly. -/
theorem sourcePath_correct (steps : List (Source R d × Transfer R d))
    (a : Source R d) (x : Vec R d) :
    sourcePath a steps x =
      a (pathApply (steps.map Prod.snd) x) + pathBirths steps x := by
  induction steps generalizing a with
  | nil => simp [sourcePath, pathApply, pathBirths]
  | cons step rest ih =>
      rcases step with ⟨b, m⟩
      rw [sourcePath, ih]
      simp [pathBirths, pathApply, pushSource, add_assoc, add_comm, add_left_comm]

/-- Paper Theorem 3(e): a path certificate may use arbitrary consecutive chunks. -/
theorem pathTransfer_chunks (chunks : List (List (Transfer R d))) :
    pathTransfer (chunks.map pathTransfer) = pathTransfer chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      simp only [List.map_cons, List.flatten_cons, pathTransfer, ih, pathTransfer_append]

/-- Paper Theorem 3(f): at most one selected chunk per inspected binary digit. -/
theorem selectedChunks_bound (candidates : List (Bool × List (Transfer R d))) :
    (selectedChunks candidates).length ≤ candidates.length := by
  induction candidates with
  | nil => simp [selectedChunks]
  | cons candidate rest ih =>
      rcases candidate with ⟨flag, chunk⟩
      cases flag <;> simp only [selectedChunks, List.length_cons] <;> omega

/-- The exact operation-count consequence used by the indexed implementation.
    There are nodes-1 virtual edges, each budgeted L+1 products, and nodes
    vector operations. L is the ancestor-table height. -/
theorem virtual_query_budget (s : Skeleton R d) (L : ℕ) :
    (s.nodes - 1) * (L + 1) + s.nodes =
      (2 * s.tips - 2) * (L + 1) + (2 * s.tips - 1) := by
  have hn := skeleton_nodes s
  have hp := skeleton_tips_pos s
  have h1 : s.nodes = 2 * s.tips - 1 := by omega
  have h2 : s.nodes - 1 = 2 * s.tips - 2 := by omega
  rw [h2, h1]

end SparseInsertion
