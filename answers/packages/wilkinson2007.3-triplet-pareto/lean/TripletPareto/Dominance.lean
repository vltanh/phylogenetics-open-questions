module

public import TripletPareto.Packing
public import TripletPareto.Patterns
public import TripletPareto.Comparisons

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

theorem recover_products (qs : List Triple) (s t : Tree) :
    ((List.range qs.length).map fun i =>
       entry i (resolution qs (fun q => decide (Displays s q))) *
       entry i (resolution qs (fun q => decide (Displays t q)))).sum =
    (qs.map fun q => if Displays s q ∧ Displays t q then 1 else 0).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,
      List.map_map,Function.comp_def,entry,first_bit,skip_bit,decide_eq_true_eq]
    unfold entry at ih
    rw [ih]
    by_cases a : Displays s q <;> by_cases b : Displays t q <;> simp [a,b]

theorem recover_overlap (s t : Tree) :
    overlapBits (patternOf s) (patternOf t) = overlap s t := by
  have a := recover_products validTriples s t
  rw [show validTriples.length = 60 by decide +kernel] at a
  exact a

theorem decode_profile (P : List Tree) (t : Tree) :
    profilePoints P (patternOf t) = agreement P t := by
  simp only [profilePoints,recover_overlap,agreement]

theorem blend_add (L : Mixture) (f g : Nat → Nat) :
    blend L (fun w => f w + g w) = blend L f + blend L g := by
  simp only [blend,Nat.mul_add,sum_map_add]

theorem blend_upper (L : Mixture) (f : Nat → Nat) (r k : Nat)
    (b : ∀ z ∈ L, f z.1 + r ≤ k) : blend L f + mass L * r ≤ mass L * k := by
  induction L with
  | nil => simp [blend,mass]
  | cons z L ih =>
    have t := ih (fun x m => b x (by simp [m]))
    have u := Nat.mul_le_mul_left z.2 (b z (by simp))
    unfold mass blend at t ⊢
    simp only [List.map_cons,List.sum_cons,Nat.mul_one,Nat.add_mul,Nat.mul_add] at t u ⊢
    omega

theorem profile_compare (G : List Nat) (w : Nat) (L : Mixture)
    (d : Nat)
    (h : ∀ v ∈ G, mass L * overlapBits v w + d ≤ blend L (overlapBits v))
    (P : List Tree) (p : ∀ t ∈ P, patternOf t ∈ G) :
    mass L * profilePoints P w + P.length * d ≤ blend L (profilePoints P) := by
  induction P with
  | nil => simp [profilePoints]
  | cons t P ih =>
    have b := ih (fun s m => p s (by simp [m]))
    have h₁ := h _ (p t (by simp))
    unfold profilePoints at b ⊢
    simp only [List.length_cons,List.map_cons,List.sum_cons,blend_add,Nat.mul_add,Nat.succ_mul]
    omega

theorem profile_bound (M : Mask) (w : Nat) (L : Mixture)
    (h : checkedMix M w L = true) (P : List Tree) (p : ∀ t ∈ P, preserves M t) :
    mass L * profilePoints P w + P.length * margin M w ≤ blend L (profilePoints P) :=
  profile_compare _ _ _ _ (mix_dominates _ _ _ h).2.2 _ (fun t a => in_ballots (p t a))

/-- `lem:mixture` Every violating pattern has a certified nonnegative mixture of preserving competitors dominating it on the allowed input patterns. -/
theorem dominating_mixture (M : Mask) (m : M ∈ smallMasks) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2)) :
    ∃ L, 0 < mass L ∧ (∀ z ∈ L, z.1 ∈ ballots M) ∧
      ∀ P, (∀ s ∈ P, preserves M s) →
        mass L * profilePoints P (patternOf t) + P.length * margin M (patternOf t) ≤
          blend L (profilePoints P) := by
  obtain ⟨L,h⟩ := verified_mix _ m _ (in_challengers c e)
  obtain ⟨pos,g,_⟩ := mix_dominates _ _ _ h
  exact ⟨L,pos,g,profile_bound _ _ _ h⟩

/-- `thm:small` Through six taxa a preserving competitor scores at least as well as a violator. Strict improvement fails only for a balanced pattern on all six labels. -/
theorem small_dominance (M : Mask) (m : M ∈ smallMasks) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, preserves M s) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2)) :
    ∃ u, preserves M u ∧ agreement P t + margin M (patternOf t) ≤ agreement P u := by
  obtain ⟨L,pos,g,bound⟩ := dominating_mixture _ m _ c e
  have b := bound P p
  have len : 0 < P.length := by cases P <;> simp_all
  apply Classical.byContradiction
  intro no
  have low (z) (h : z ∈ L) :
      profilePoints P z.1 < profilePoints P (patternOf t) + margin M (patternOf t) := by
    obtain ⟨u,a,d⟩ := realize_ballot (g z h)
    rw [← d,decode_profile,decode_profile]
    exact Nat.lt_of_not_ge (fun f => no ⟨u,a,f⟩)
  cases k : margin M (patternOf t) with
  | zero =>
    rw [k,Nat.mul_zero] at b
    have l := blend_upper L (profilePoints P) 1 (profilePoints P (patternOf t))
      (fun z h => by have q := low z h; rw [k] at q; omega)
    rw [Nat.mul_one] at l
    omega
  | succ j =>
    have f := margin_le M (patternOf t)
    have jz : j = 0 := by omega
    subst j
    rw [k,Nat.mul_one] at b
    have l := blend_upper L (profilePoints P) 0 (profilePoints P (patternOf t))
      (fun z h => by have q := low z h; rw [k] at q; omega)
    omega

/-- `cor:threshold` A maximizing violator requires six labels and the pattern of a balanced witness. -/
theorem small_exception (M : Mask) (m : M ∈ smallMasks) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, preserves M s) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2))
    (mx : ∀ u, completeTree M u → agreement P u ≤ agreement P t) :
    M = 63 ∧ patternOf t ∈ balancedPatterns ∧
    ∃ u, preserves M u ∧ agreement P t = agreement P u := by
  obtain ⟨u,a,b⟩ := small_dominance _ m _ ne p _ c e
  have d := mx u a.1
  unfold margin at b
  split at b
  · rename_i h
    exact ⟨h.1,h.2,u,a,by omega⟩
  omega

end
end TripletPareto
