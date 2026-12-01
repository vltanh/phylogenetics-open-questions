module
public import Mathlib
@[expose] public noncomputable section
namespace ColorQuotas

structure Quota where
  start : ℕ
  stop : ℕ
  lower : ℕ
  upper : ℕ
deriving DecidableEq

structure Template (d : ℕ) where
  count : ℕ
  order : Equiv.Perm (Fin d)
  allowed : Finset (Finset (Fin d))
  quotas : Finset Quota

structure Instance (d t : ℕ) where
  supply : Fin d → ℕ
  cliques : Finset (Fin d)
  edges : Finset (Fin d × Fin d)
  profile : Fin t → Template d

abbrev Vertex {d t : ℕ} (G : Instance d t) := Sigma (fun i : Fin d => Fin (G.supply i))
abbrev Color {d t : ℕ} (G : Instance d t) := Sigma (fun j : Fin t => Fin ((G.profile j).count))

def interval {d : ℕ} (v : Fin d → ℕ) (order : Equiv.Perm (Fin d)) (a b : ℕ) : ℕ :=
  ∑ i : Fin d, if a ≤ i.val ∧ i.val < b then v (order i) else 0

def allowed {d t : ℕ} (G : Instance d t) (j : Fin t) (S : Finset (Fin d)) : Prop :=
  S.Nonempty ∧ S ∈ (G.profile j).allowed ∧
  ∀ i ∈ S, ∀ k ∈ S, (i,k) ∉ G.edges

def adjacent {d t : ℕ} (G : Instance d t) (u v : Vertex G) : Prop :=
  (u.1 = v.1 ∧ u ≠ v ∧ u.1 ∈ G.cliques) ∨
  (u.1,v.1) ∈ G.edges ∨ (v.1,u.1) ∈ G.edges

noncomputable def occupancy {d t : ℕ} {G : Instance d t}
    (f : Vertex G → Color G) (c : Color G) (i : Fin d) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : Fin (G.supply i) => f ⟨i,x⟩ = c)).card

def graphColorable {d t : ℕ} (G : Instance d t) : Prop :=
  ∃ f : Vertex G → Color G, (∀ u v, adjacent G u v → f u ≠ f v) ∧
    ∀ c : Color G,
      allowed G c.1 (Finset.univ.filter (fun i => 0 < occupancy f c i)) ∧
      ∀ q ∈ (G.profile c.1).quotas,
        q.lower ≤ interval (occupancy f c) (G.profile c.1).order q.start q.stop ∧
        interval (occupancy f c) (G.profile c.1).order q.start q.stop ≤ q.upper

def aggregate {d t : ℕ} (G : Instance d t) : Prop :=
  ∃ (x : Fin t → Finset (Fin d) → ℕ) (y : Fin t → Finset (Fin d) → Fin d → ℕ),
    (∀ j, ∑ S, x j S = (G.profile j).count) ∧
    (∀ i, ∑ j, ∑ S, y j S i = G.supply i) ∧
    ∀ j S, (¬ allowed G j S → x j S = 0) ∧
      (∀ i, (i ∉ S → y j S i = 0) ∧
        (i ∈ S → x j S ≤ y j S i ∧
          y j S i ≤ x j S * (if i ∈ G.cliques then 1 else G.supply i))) ∧
      ∀ q ∈ (G.profile j).quotas,
        q.lower * x j S ≤ interval (y j S) (G.profile j).order q.start q.stop ∧
        interval (y j S) (G.profile j).order q.start q.stop ≤ q.upper * x j S

def prefix {d : ℕ} (v : Fin d → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin d, if i.val < k then v i else 0

def residue (p m s : ℕ) := (p+m-1-s)/m

def row {d : ℕ} (v : Fin d → ℕ) (m : ℕ) (s : Fin m) (i : Fin d) : ℕ :=
  residue (prefix v (i.val+1)) m s.val - residue (prefix v i.val) m s.val

noncomputable def rowKinds {d m : ℕ} (v : Fin d → ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact Finset.univ.image (fun s : Fin m => row v m s)

noncomputable def twoSides {t : ℕ} (w : Fin t → ℕ) (a b : ℕ) : Instance 2 t := by
  classical
  exact { supply := fun i => if i = 0 then a else b
          cliques := ∅
          edges := {(0,1)}
          profile := fun j => { count := 1, order := Equiv.refl _,
            allowed := Finset.univ, quotas := {⟨0,2,w j,w j⟩} } }

end ColorQuotas

namespace ColorQuotasChallenge
open ColorQuotas

theorem row_totals {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ) (i : Fin d) :
    ∑ s : Fin m, row v m s i = v i := by
  sorry

theorem rounded_intervals {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ)
    (s : Fin m) (a b : ℕ) (hab : a ≤ b) (hbd : b ≤ d) :
    let n := interval v (Equiv.refl _) a b
    interval (row v m s) (Equiv.refl _) a b ∈ ({n/m, (n+m-1)/m} : Finset ℕ) := by
  sorry

theorem few_rows {d m : ℕ} (hm : 0 < m) (v : Fin d → ℕ) :
    (rowKinds (m := m) v).card ≤ d+1 := by
  sorry

theorem feasible_iff {d t : ℕ} (G : Instance d t)
    (hsize : ∀ i, 0 < G.supply i)
    (hloop : ∀ i, (i,i) ∉ G.edges)
    (hq : ∀ j, ∀ q ∈ (G.profile j).quotas, q.start < q.stop ∧ q.stop ≤ d ∧ q.lower ≤ q.upper) :
    graphColorable G ↔ aggregate G := by
  sorry

theorem bipartite_subset_sum {t : ℕ} (w : Fin t → ℕ) (a b : ℕ)
    (hw : ∀ j, 0 < w j) (ha : 0 < a) (hb : 0 < b) (ht : ∑ j, w j = a+b) :
    graphColorable (twoSides w a b) ↔ ∃ S : Finset (Fin t), ∑ j ∈ S, w j = a := by
  sorry

end ColorQuotasChallenge
