module

public import BlobLevels.GridDefs

@[expose] public noncomputable section

open BlobLevels Finset

namespace BlobLevelsProof

lemma early_split (α : ℝ) (pre post : List Step) (z : Step) (initial : Edges)
    (hpre : ∀ w ∈ pre, w.1 < α) (hz : α ≤ z.1) :
    pick false α (pre ++ z :: post) initial = z.2 := by
  induction pre with
  | nil => simp [pick,hz.not_gt]
  | cons w ws ih =>
    simp only [List.cons_append,pick,Bool.false_eq_true,ite_false,ite_eq_left (hpre w List.mem_cons_self)]
    exact ih (fun v hv => hpre v (List.mem_cons_of_mem w hv))

lemma late_start (α : ℝ) (zs : List Step) (initial : Edges)
    (hok : ∀ w ∈ zs, α ≤ w.1) :
    pick true α zs initial = initial := by
  induction zs with
  | nil => rfl
  | cons w ws ih =>
    simp only [pick,ite_true,ite_eq_right (hok w List.mem_cons_self).not_gt]
    exact ih (fun v hv => hok v (List.mem_cons_of_mem w hv))

lemma late_split (α : ℝ) (pre post : List Step) (z u : Step) (initial : Edges)
    (hz : z.1 < α) (hpost : ∀ w ∈ u :: post, α ≤ w.1) :
    pick true α (pre ++ z :: u :: post) initial = u.2 := by
  induction pre generalizing initial with
  | nil =>
    rw [List.nil_append,pick,ite_eq_left rfl,ite_eq_left hz]
    exact late_start _ _ _ hpost
  | cons w ws ih =>
    rw [List.cons_append,pick,ite_eq_left rfl]
    apply ih

lemma post_star_gap (α p : ℝ) (e : Edges) (late : Bool) (h : α < p) (ha : α < 1) :
    pick late α [(p,e),(1,∅)] e = e ∧ pick late α [(1,∅)] ∅ = ∅ := by
  cases late <;> simp [pick,h.not_gt,ha.not_gt]

end BlobLevelsProof
