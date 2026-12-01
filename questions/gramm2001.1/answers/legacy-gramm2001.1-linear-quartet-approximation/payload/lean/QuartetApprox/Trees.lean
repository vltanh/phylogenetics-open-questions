module
public import QuartetApprox.Defs
public section
namespace QuartetApprox

private theorem combine_comm (a b : Fragment) : combine a b = combine b a := by
  cases a <;> cases b <;> simp [combine,min_comm,max_comm]

private theorem left_empty (a : Fragment) : combine .empty a = a := by cases a <;> rfl
private theorem right_empty (a : Fragment) : combine a .empty = a := by cases a <;> rfl

theorem substitution {α β} (f : β → Fragment) (g : α → Tree β) (t : Tree α) :
    summarize f (substitute g t) = summarize (summarize f ∘ g) t := by
  induction t with
  | tip x => rfl
  | fork a b ha hb => simp [substitute,summarize,ha,hb]

private theorem short_append (a b : List Fragment) (h : (a++b).length≤2) :
    reduce (a++b)=combine (reduce a) (reduce b) := by
  cases a with
  | nil => simp [reduce,left_empty]
  | cons u a =>
    cases a with
    | nil => simp [reduce,right_empty]
    | cons v a =>
      cases b with
      | nil => simp [reduce,right_empty]
      | cons w b => simp at h

private theorem short_summary {α} (t : Tree α) (f : α → Fragment)
    (h : (pieces f t).length≤2) : summarize f t=reduce (pieces f t) := by
  induction t with
  | tip x =>
    by_cases hx : f x = .empty <;> simp [summarize,pieces,hx,reduce,right_empty]
  | fork a b ha hb =>
    simp only [pieces,List.length_append] at h
    rw [summarize, pieces,short_append _ _ (by simpa),ha (by omega),hb (by omega)]

private theorem perm_short {xs ys : List Fragment} (hp : xs.Perm ys)
    (h : xs.length≤2) : reduce xs=reduce ys := by
  induction hp with
  | nil => rfl
  | cons x p ih => simp only [List.length_cons] at h; simp [reduce] at ih ⊢; exact congrArg _ (ih (by omega))
  | swap x y s =>
    cases s with
    | nil => simp [reduce,right_empty,combine_comm]
    | cons v t => simp at h
  | trans p q ih jh => exact (ih h).trans (jh (p.length_eq ▸ h))

/-- With at most one selected local leaf and a lower marker, the edge
restriction is independent of how the local tree is resolved. -/
theorem edge_stability {α β} (a : Tree α) (b : Tree β) (f : α → Fragment) (g : β → Fragment)
    (same : (pieces f a).Perm (pieces g b)) (few : (pieces f a).length≤2) :
    summarize f a = summarize g b := by
  rw [short_summary a f few,short_summary b g (same.length_eq ▸ few)]
  exact perm_short same few

theorem quartet_witness (t u : Fin 15) (different : split t ≠ split u) :
    ∃ j : Fin 4, omitted t j ≠ omitted u j := by
  decide +revert

end QuartetApprox
