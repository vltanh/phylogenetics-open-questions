module

public import QuartetApprox.IndividualRequest

/-! The weighted undirected close-pair cut in Min-Cut-Split.
This module uses the original Request, Tree, summarize and tripleLoss definitions.
It proves the cut/comparator step independently of how a minimum cut is computed.
-/

@[expose] public section
namespace QuartetApprox.MinCut

/-- An overestimate of the colors present in a summary. -/
def support : Fragment → Finset (Fin 3)
  | .empty => ∅
  | .one i => {i}
  | .pair i j => {i,j}
  | .resolved _ => Finset.univ
  | .invalid => Finset.univ

theorem support_combine (a b : Fragment) :
    support a ∪ support b ⊆ support (combine a b) := by
  cases a <;> cases b <;> simp [support, combine]
  rename_i x y
  rcases le_total x y with h | h
  · simp [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    exact hz.symm

/-- Every actually selected leaf color survives in the summary support. -/
theorem mem_summary_support {α : Type*} (t : Tree α) (f : α → Fragment)
    (x : α) (hx : x ∈ labels t) (c : Fin 3) (hc : c ∈ support (f x)) :
    c ∈ support (summarize f t) := by
  induction t with
  | tip y =>
    have hxy : x=y := by simpa [labels] using hx
    subst x
    exact hc
  | fork l r hl hr =>
    apply support_combine (summarize f l) (summarize f r)
    rcases List.mem_append.mp hx with hx | hx
    · exact Finset.mem_union_left _ (hl hx)
    · exact Finset.mem_union_right _ (hr hx)

theorem combine_resolved_two_cases (a b : Fragment)
    (h : combine a b = .resolved 2) :
    a = .empty ∨ b = .empty ∨ a = .one 2 ∨ b = .one 2 := by
  cases a <;> cases b <;> simp [combine] at h ⊢ <;> aesop

/-- If each side contains a preferred-pair color, the root cannot display that pair. -/
theorem combine_ne_resolved_two (a b : Fragment)
    (ha : (0 : Fin 3) ∈ support a ∨ (1 : Fin 3) ∈ support a)
    (hb : (0 : Fin 3) ∈ support b ∨ (1 : Fin 3) ∈ support b) :
    combine a b ≠ .resolved 2 := by
  intro h
  rcases combine_resolved_two_cases a b h with h | h | h | h
  all_goals simp_all [support]

variable {α : Type*} [DecidableEq α]

theorem close_one_mem_support (t : Tree α) (r : Request α)
    (h : r.close₁ ∈ labels t) : (0 : Fin 3) ∈ support (summarize (queryColor r) t) := by
  apply mem_summary_support t (queryColor r) r.close₁ h 0
  simp [queryColor, support]

theorem close_two_mem_support (t : Tree α) (r : Request α)
    (hne : r.close₂ ≠ r.close₁) (h : r.close₂ ∈ labels t) :
    (1 : Fin 3) ∈ support (summarize (queryColor r) t) := by
  apply mem_summary_support t (queryColor r) r.close₂ h 1
  simp [queryColor, support, hne]

def separates (A : Finset α) (x y : α) : Prop :=
  (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)

instance (A : Finset α) (x y : α) : Decidable (separates A x y) :=
  inferInstanceAs (Decidable ((x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)))

/-- Each request contributes its weight exactly when its undirected close pair is cut. -/
def cutCost (requests : List (Request α)) (A : Finset α) : Nat :=
  (requests.map fun r => if separates A r.close₁ r.close₂ then r.weight else 0).sum

theorem root_cut_request (l r : Tree α) (q : Request α)
    (h₁ : q.close₁ ∈ labels (.fork l r))
    (h₂ : q.close₂ ∈ labels (.fork l r))
    (hsep : separates (labels l).toFinset q.close₁ q.close₂) :
    summarize (queryColor q) (.fork l r) ≠ .resolved 2 := by
  have hne : q.close₂ ≠ q.close₁ := by
    intro h
    rw [h] at hsep
    simp [separates] at hsep
  suffices hs :
      ((0 : Fin 3) ∈ support (summarize (queryColor q) l) ∨
        (1 : Fin 3) ∈ support (summarize (queryColor q) l)) ∧
      ((0 : Fin 3) ∈ support (summarize (queryColor q) r) ∨
        (1 : Fin 3) ∈ support (summarize (queryColor q) r)) by
    exact combine_ne_resolved_two _ _ hs.1 hs.2
  rcases hsep with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · constructor
    · exact Or.inl (close_one_mem_support l q (List.mem_toFinset.mp hl))
    · right
      apply close_two_mem_support r q hne
      rcases List.mem_append.mp h₂ with h | h
      · exact False.elim (hr (List.mem_toFinset.mpr h))
      · exact h
  · constructor
    · exact Or.inr (close_two_mem_support l q hne (List.mem_toFinset.mp hl))
    · left
      apply close_one_mem_support r q
      rcases List.mem_append.mp h₁ with h | h
      · exact False.elim (hr (List.mem_toFinset.mpr h))
      · exact h

/-- The comparison tree's actual root cut has no more weight than its actual loss. -/
theorem root_cut_le_loss (l r : Tree α) (requests : List (Request α))
    (cover : ∀ q ∈ requests, q.close₁ ∈ labels (.fork l r) ∧
      q.close₂ ∈ labels (.fork l r)) :
    cutCost requests (labels l).toFinset ≤ tripleLoss (.fork l r) requests := by
  revert cover
  induction requests with
  | nil => intro _; simp [cutCost, tripleLoss]
  | cons q rs ih =>
    intro cover
    have htail := ih (fun p hp => cover p (List.mem_cons_of_mem q hp))
    have hhead : (if separates (labels l).toFinset q.close₁ q.close₂ then q.weight else 0) ≤
        (if summarize (queryColor q) (.fork l r) = .resolved 2 then 0 else q.weight) := by
      by_cases hs : separates (labels l).toFinset q.close₁ q.close₂
      · have hh := root_cut_request l r q (cover q (by simp)).1 (cover q (by simp)).2 hs
        simp [hs, hh]
      · simp [hs]
    calc
      cutCost (q::rs) (labels l).toFinset =
          (if separates (labels l).toFinset q.close₁ q.close₂ then q.weight else 0) +
            cutCost rs (labels l).toFinset := by simp [cutCost]
      _ ≤ tripleLoss (.fork l r) [q] + tripleLoss (.fork l r) rs := by
        rw [tripleLoss_one]
        exact Nat.add_le_add hhead htail
      _ = tripleLoss (.fork l r) (q::rs) := by simp [tripleLoss]

end QuartetApprox.MinCut
