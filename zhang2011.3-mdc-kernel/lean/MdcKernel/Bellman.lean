import MdcKernel.Graft

namespace MdcKernel
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Cluster weight table underlying exact subset dynamic programming. -/
def weight (g : ι → Tree α) (a : Finset α) : ℕ := ∑ i, extra (g i) a

def treeWeight (w : Finset α → ℕ) (s : Tree α) : ℕ := ∑ a ∈ clades s, w a

 theorem total_eq_treeWeight (g : ι → Tree α) (s : Tree α) :
    total g s = treeWeight (weight g) s := by
  unfold total dc treeWeight weight
  exact Finset.sum_comm

 theorem treeWeight_node (w : Finset α → ℕ) (l r : Tree α)
    (hd : Disjoint (leaves l) (leaves r)) :
    treeWeight w (.node l r) =
      w (leaves l ∪ leaves r) + treeWeight w l + treeWeight w r := by
  unfold treeWeight
  rw [clades, Finset.sum_insert (root_not_child_clades hd),
    Finset.sum_union (disjoint_clades hd)]
  omega

/-- A lower certificate for every tree on a subset of `u`. The displayed
inequalities are exactly the singleton and split checks in a subset DP. -/
def Bellman (u : Finset α) (w p : Finset α → ℕ) : Prop :=
  (∀ x ∈ u, p {x} ≤ w {x}) ∧
  ∀ a b : Finset α, a.Nonempty → b.Nonempty → Disjoint a b →
    a ∪ b ⊆ u → p (a ∪ b) ≤ w (a ∪ b) + p a + p b

 theorem bellman_lower_bound (u : Finset α) (w p : Finset α → ℕ)
    (hp : Bellman u w p) (s : Tree α) (hs : Valid s) (hu : leaves s ⊆ u) :
    p (leaves s) ≤ treeWeight w s := by
  induction s with
  | leaf x =>
      have hx : x ∈ u := hu (by simp [leaves])
      simpa [leaves, treeWeight, clades] using hp.1 x hx
  | node l r ihl ihr =>
      obtain ⟨hl, hr, hd⟩ := hs
      have hlu : leaves l ⊆ u := Finset.subset_union_left.trans hu
      have hru : leaves r ⊆ u := Finset.subset_union_right.trans hu
      have hleft := ihl hl hlu
      have hright := ihr hr hru
      have hsplit := hp.2 (leaves l) (leaves r) (leaves_nonempty l)
        (leaves_nonempty r) hd hu
      rw [treeWeight_node w l r hd]
      exact hsplit.trans (by omega)

/-- A potential table and a literal tree attaining its root value certify an
exact local MDC optimum, not merely the consistency of an abstract score table. -/
 theorem bellman_mdc_certificate (u : Finset α) (g : ι → Tree α)
    (p : Finset α → ℕ) (hp : Bellman u (weight g) p)
    (s : Tree α) (hs : Valid s) (hleaves : leaves s = u)
    (hattain : total g s = p u) :
    ∀ t, Valid t → leaves t = u → total g s ≤ total g t := by
  intro t ht htu
  have hbound := bellman_lower_bound u (weight g) p hp t ht
    (htu ▸ Finset.Subset.refl u)
  rw [htu, ← total_eq_treeWeight g t] at hbound
  rw [hattain]
  exact hbound

/-- The number of ordered disjoint assignments of elements of a d-set to
left child, right child, or neither is exactly 3^d. -/
 theorem split_assignment_count (d : ℕ) :
    Fintype.card (Fin d → Fin 3) = 3 ^ d := by simp

end MdcKernel

namespace MdcKernel

/-- Three literal labelled triplets, used only to document the published
minimum-rooted-triplet-inconsistency boundary for incomplete inputs. -/
def triplet0 : Tree (Fin 3) := .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)
def triplet1 : Tree (Fin 3) := .node (.node (.leaf 0) (.leaf 2)) (.leaf 1)
def triplet2 : Tree (Fin 3) := .node (.node (.leaf 1) (.leaf 2)) (.leaf 0)

 theorem triplet_dc_table :
    (dc triplet0 triplet0, dc triplet0 triplet1, dc triplet0 triplet2) =
      (0, 1, 1) := by decide

end MdcKernel
