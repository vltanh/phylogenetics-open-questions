import MinSGTGap.Paths

namespace MinSGTGap

theorem lcp_ne_nil {p q : Path} (h : lcp p q ≠ []) : p ≠ [] ∧ q ≠ [] := by
  constructor
  · intro hp; subst p; exact h rfl
  · intro hq; subst q; cases p <;> exact h rfl

theorem localCost_nonneg (p q : Path) : 0 ≤ localCost p q := by
  have hp := lcp_prefix_left p q
  have hq := lcp_prefix_right p q
  have hpl := prefix_length hp
  have hql := prefix_length hq
  by_cases hd : lcp p q = p ∨ lcp p q = q
  · simp only [localCost,if_pos hd]
    have hpi : ((lcp p q).length : ℤ) ≤ p.length := by exact_mod_cast hpl
    have hqi : ((lcp p q).length : ℤ) ≤ q.length := by exact_mod_cast hql
    omega
  · have hpn : (lcp p q).length ≠ p.length := by
      intro heq; exact hd (Or.inl (prefix_eq_of_length hp heq))
    have hqn : (lcp p q).length ≠ q.length := by
      intro heq; exact hd (Or.inr (prefix_eq_of_length hq heq))
    have hps : (lcp p q).length < p.length := by omega
    have hqs : (lcp p q).length < q.length := by omega
    simp only [localCost,if_neg hd]
    have hpi : ((lcp p q).length : ℤ) < p.length := by exact_mod_cast hps
    have hqi : ((lcp p q).length : ℤ) < q.length := by exact_mod_cast hqs
    omega

theorem localCost_upper {p q : Path} {H : ℕ}
    (hp : p.length ≤ H) (hq : q.length ≤ H) : localCost p q ≤ 2 * (H : ℤ) + 1 := by
  have hpi : (p.length : ℤ) ≤ H := by exact_mod_cast hp
  have hqi : (q.length : ℤ) ≤ H := by exact_mod_cast hq
  have hm : 0 ≤ ((lcp p q).length : ℤ) := by positivity
  unfold localCost
  split_ifs <;> omega

/-- A literal local reconciliation cost changes by K times the number of
new species-root-cut crossings at this gene vertex. -/
theorem localCost_stretch (K : ℕ) (p q : Path) :
    localCost (stretch K p) (stretch K q) = localCost p q +
      (K : ℤ) * (rootIndicator p + rootIndicator q - 2 * rootIndicator (lcp p q)) := by
  have heq (a b : Path) : stretch K a = stretch K b ↔ a = b :=
    (stretch_injective K).eq_iff
  simp only [localCost,lcp_stretch,heq,stretch_length]
  split_ifs <;> ring

variable {A : Type*} [DecidableEq A]

theorem dlCost_nonneg (address : A → Path) (t : Tree A) : 0 ≤ dlCost address t := by
  induction t with
  | leaf a => simp [dlCost]
  | fork l r ihl ihr =>
    have hlocal := localCost_nonneg (lca address l) (lca address r)
    simp only [dlCost]
    omega

theorem dlCost_upper (address : A → Path) (t : Tree A) {H : ℕ}
    (h : ∀ a ∈ leaves t, (address a).length ≤ H) :
    dlCost address t ≤ (internalCount t : ℤ) * (2 * (H : ℤ) + 1) := by
  induction t with
  | leaf a => simp [dlCost,internalCount]
  | fork l r ihl ihr =>
    have hl : ∀ a ∈ leaves l, (address a).length ≤ H :=
      fun a ha => h a (Finset.mem_union.mpr (Or.inl ha))
    have hr : ∀ a ∈ leaves r, (address a).length ≤ H :=
      fun a ha => h a (Finset.mem_union.mpr (Or.inr ha))
    have hlocal := localCost_upper (lca_length_bound address hl) (lca_length_bound address hr)
    have il := ihl hl
    have ir := ihr hr
    simp only [dlCost,internalCount,Nat.cast_add,Nat.cast_one]
    nlinarith

theorem coefficient_zero_of_pure (address : A → Path) (t : Tree A)
    (h : lca address t ≠ []) : crossingCoefficient address t = 0 := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr =>
    have hn := lcp_ne_nil h
    simp only [crossingCoefficient,ihl hn.1,ihr hn.2,rootIndicator,
      if_neg hn.1,if_neg hn.2,if_neg h]
    norm_num

theorem coefficient_frontier (address : A → Path) (t : Tree A)
    (h : ∀ a ∈ leaves t, address a ≠ []) :
    crossingCoefficient address t = (frontier address t).length - rootIndicator (lca address t) := by
  induction t with
  | leaf a =>
    have ha : address a ≠ [] := h a (by simp [leaves])
    simp [crossingCoefficient,frontier,lca,rootIndicator,ha]
  | fork l r ihl ihr =>
    by_cases hn : lca address (.fork l r) = []
    · have hl : ∀ a ∈ leaves l, address a ≠ [] :=
        fun a ha => h a (Finset.mem_union.mpr (Or.inl ha))
      have hr : ∀ a ∈ leaves r, address a ≠ [] :=
        fun a ha => h a (Finset.mem_union.mpr (Or.inr ha))
      simp only [crossingCoefficient,ihl hl,ihr hr,frontier,if_pos hn,
        List.length_append,Nat.cast_add,rootIndicator,if_pos hn]
      ring
    · rw [coefficient_zero_of_pure address (.fork l r) hn]
      simp [frontier,hn,rootIndicator]

/-- This is proved by expanding the literal LCA cost at every gene vertex;
no reconciliation-cost identity is assumed. -/
theorem dlCost_stretch (K : ℕ) (address : A → Path) (t : Tree A) :
    dlCost (stretch K ∘ address) t = dlCost address t +
      (K : ℤ) * crossingCoefficient address t := by
  induction t with
  | leaf a => simp [dlCost,crossingCoefficient]
  | fork l r ihl ihr =>
    simp only [dlCost,ihl,ihr,lca_stretch,localCost_stretch,crossingCoefficient,lca]
    ring

theorem stretch_frontier_cost (K : ℕ) (address : A → Path) (t : Tree A)
    (h : ∀ a ∈ leaves t, address a ≠ []) (hroot : lca address t = []) :
    dlCost (stretch K ∘ address) t = dlCost address t + (K : ℤ) * (frontier address t).length := by
  rw [dlCost_stretch,coefficient_frontier address t h]
  simp [hroot,rootIndicator]

end MinSGTGap
