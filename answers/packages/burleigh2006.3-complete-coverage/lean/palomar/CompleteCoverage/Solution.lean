import Mathlib

namespace CompleteCoverageChallenge

universe u v

section Part0
/-!
Finite, literal rooted binary trees, tree restriction, and the two-comb family.
The empty value is an internal convenience for pruning; valid nonempty values
have exactly two nonempty children at every internal vertex.
-/


noncomputable section

inductive Tree (α : Type u) where
  | empty : Tree α
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

variable {α : Type u} [DecidableEq α]

def join : Tree α → Tree α → Tree α
  | .empty, t => t
  | t, .empty => t
  | s, t => .fork s t

def leaves : Tree α → Finset α
  | .empty => ∅
  | .leaf a => {a}
  | .fork s t => leaves s ∪ leaves t

def Valid : Tree α → Prop
  | .empty => True
  | .leaf _ => True
  | .fork s t => s ≠ .empty ∧ t ≠ .empty ∧ Valid s ∧ Valid t ∧
      Disjoint (leaves s) (leaves t)

def Clade (C : Finset α) : Tree α → Prop
  | .empty => False
  | .leaf a => C = {a}
  | .fork s t => C = leaves s ∪ leaves t ∨ Clade C s ∨ Clade C t

instance (C : Finset α) (t : Tree α) : Decidable (Clade C t) := by
  induction t with
  | empty => exact inferInstanceAs (Decidable False)
  | leaf a => exact inferInstanceAs (Decidable (C = {a}))
  | fork s t ihs iht =>
      letI := ihs
      letI := iht
      exact inferInstanceAs
        (Decidable (C = leaves s ∪ leaves t ∨ Clade C s ∨ Clade C t))

def restrict (keep : α → Bool) : Tree α → Tree α
  | .empty => .empty
  | .leaf a => if keep a then .leaf a else .empty
  | .fork s t => join (restrict keep s) (restrict keep t)

/-- A right comb. Its nontrivial clades are its suffixes. -/
def comb : List α → Tree α
  | [] => .empty
  | a :: xs => join (.leaf a) (comb xs)

/-- c lists the target clade, d its complement. -/
def bicomb (c d : List α) (b : α → Bool) : Tree α :=
  join (comb ((c ++ d).filter b))
    (comb ((d ++ c).filter (fun x => !(b x))))

def flip (x : α) (b : α → Bool) : α → Bool :=
  Function.update b x (!(b x))

def factor (b : Bool) : ℝ := if b then -1 else 1

section Finite
variable [Fintype α]

def sign (b : α → Bool) : ℝ := ∏ x, factor (b x)

def denominator (α : Type u) [Fintype α] : ℝ := 2 ^ Fintype.card α

/-- s is either 1 or -1; the two choices are uniform parity laws. -/
def maskMass (s : ℝ) (b : α → Bool) : ℝ :=
  (1 + s * sign b) / denominator α

def maskExpectation (s : ℝ) (f : (α → Bool) → ℝ) : ℝ :=
  ∑ b, maskMass s b * f b

def indicator (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

def cladeProbability (c d : List α) (s : ℝ) : ℝ :=
  maskExpectation s (fun b => indicator (Clade c.toFinset (bicomb c d b)))

def targetMask (C : Finset α) (x : α) : Bool := decide (x ∈ C)

/-- A complete record includes its mask. Zero weights permit absent mask types. -/
def observedExpectation (c d : List α) (w : (α → Bool) → ℝ)
    (s : ℝ) (f : (α → Bool) → Tree α → ℝ) : ℝ :=
  ∑ keep, w keep * maskExpectation s
    (fun b => f keep (restrict keep (bicomb c d b)))

end Finite

/-- Exact Bernoulli count expectation, recursively enumerating all draws. -/
def bernoulliExpectation (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m + 1, f => (1-p) * bernoulliExpectation p m f +
      p * bernoulliExpectation p m (fun k => f (k+1))

/-- Probability that a strict majority of m independent draws contains C. -/
def majoritySupport (m : ℕ) (p : ℝ) : ℝ :=
  bernoulliExpectation p m (fun k => if m < 2*k then 1 else 0)

end

end Part0

section Part1
variable {α : Type u} [DecidableEq α]

@[simp] theorem leaves_join (s t : Tree α) :
    leaves (join s t) = leaves s ∪ leaves t := by
  cases s <;> cases t <;> simp [join, leaves]

@[simp] theorem leaves_comb (xs : List α) : leaves (comb xs) = xs.toFinset := by
  induction xs with
  | nil => simp [comb, leaves]
  | cons a xs ih => simp [comb, ih, leaves]

theorem full_clade (t : Tree α) (h : t ≠ .empty) : Clade (leaves t) t := by
  cases t <;> simp_all [Clade, leaves]

theorem clade_subset {C : Finset α} {t : Tree α} (h : Clade C t) :
    C ⊆ leaves t := by
  induction t with
  | empty => exact False.elim h
  | leaf a =>
      change C = {a} at h
      simp [leaves, h]
  | fork s t ihs iht =>
      rcases h with h | h | h
      · exact h.subset
      · exact (ihs h).trans Finset.subset_union_left
      · exact (iht h).trans Finset.subset_union_right

theorem clade_join (C : Finset α) (hC : C.Nonempty) (s t : Tree α) :
    Clade C (join s t) ↔ C = leaves s ∪ leaves t ∨ Clade C s ∨ Clade C t := by
  cases s <;> cases t <;>
    simp [join, Clade, leaves, Finset.nonempty_iff_ne_empty.mp hC,
      or_assoc, or_comm, or_left_comm]

theorem valid_join {s t : Tree α} (hs : Valid s) (ht : Valid t)
    (hd : Disjoint (leaves s) (leaves t)) : Valid (join s t) := by
  cases s <;> cases t <;> simp_all [Valid, join]

theorem valid_comb (xs : List α) (h : xs.Nodup) : Valid (comb xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
      obtain ⟨ha, hx⟩ := List.nodup_cons.mp h
      apply valid_join (s := Tree.leaf a) (t := comb xs) (by trivial) (ih hx)
      simp [leaves, ha]

theorem valid_bicomb (c d : List α) (h : (c ++ d).Nodup) (b : α → Bool) :
    Valid (bicomb c d b) := by
  have h' : (d ++ c).Nodup := by
    exact List.nodup_append_comm.mp h
  apply valid_join (valid_comb _ (h.filter b))
    (valid_comb _ (h'.filter (fun x => !(b x))))
  rw [leaves_comb, leaves_comb, Finset.disjoint_left]
  intro x hx hy
  simp only [List.mem_toFinset, List.mem_filter] at hx hy
  simp [hx.2] at hy

@[simp] theorem leaves_bicomb (c d : List α) (b : α → Bool) :
    leaves (bicomb c d b) = (c ++ d).toFinset := by
  ext x
  simp only [bicomb, leaves_join, leaves_comb, Finset.mem_union,
    List.mem_toFinset, List.mem_filter, List.mem_append]
  cases b x <;> simp_all [or_comm]

@[simp] private theorem join_empty_right (t : Tree α) : join t .empty = t := by
  cases t <;> rfl

@[simp] theorem restrict_join (keep : α → Bool) (s t : Tree α) :
    restrict keep (join s t) = join (restrict keep s) (restrict keep t) := by
  cases t with
  | empty => simp only [join_empty_right, restrict]
  | leaf a => cases s <;> rfl
  | fork l r => cases s <;> rfl

@[simp] theorem restrict_comb (keep : α → Bool) (xs : List α) :
    restrict keep (comb xs) = comb (xs.filter keep) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [comb, restrict_join, restrict]
      cases h : keep a <;> simp [comb, h, ih, join]

@[simp] theorem restrict_all (t : Tree α) (h : Valid t) :
    restrict (fun _ => true) t = t := by
  induction t with
  | empty => rfl
  | leaf a => rfl
  | fork s t ihs iht =>
      rcases h with ⟨hs, ht, hvs, hvt, _⟩
      rw [restrict, ihs hvs, iht hvt]
      cases s <;> cases t <;> simp_all [join]

@[simp] theorem flip_same (x : α) (b : α → Bool) : flip x b x = !(b x) := by
  simp [flip]

@[simp] theorem flip_other (x y : α) (b : α → Bool) (h : y ≠ x) :
    flip x b y = b y := by simp [flip, h]

theorem flip_twice (x : α) (b : α → Bool) : flip x (flip x b) = b := by
  funext y
  by_cases h : y = x
  · subst y; simp
  · simp [h]

theorem restrict_bicomb_flip (c d : List α) (b keep : α → Bool)
    (x : α) (hx : keep x = false) :
    restrict keep (bicomb c d (flip x b)) = restrict keep (bicomb c d b) := by
  have hf : ∀ l : List α,
      (l.filter (flip x b)).filter keep = (l.filter b).filter keep := by
    intro l
    simp only [List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases h : y = x
    · subst y; simp [hx]
    · simp [h]
  have hg : ∀ l : List α,
      (l.filter (fun y => !(flip x b y))).filter keep =
        (l.filter (fun y => !(b y))).filter keep := by
    intro l
    simp only [List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases h : y = x
    · subst y; simp [hx]
    · simp [h]
  simp only [bicomb, restrict_join, restrict_comb, hf, hg]

theorem nontrivial_ne_singleton {C : Finset α} (hC : 2 ≤ C.card) (a : α) :
    C ≠ {a} := by
  intro h
  subst C
  simp at hC

theorem clade_comb_cons {C : Finset α} (hC : 2 ≤ C.card) (a : α) (xs : List α) :
    Clade C (comb (a :: xs)) ↔ C = (a :: xs).toFinset ∨ Clade C (comb xs) := by
  rw [comb, clade_join C (Finset.card_pos.mp (by omega)), leaves_comb]
  simp [leaves, Clade, nontrivial_ne_singleton hC a]

theorem clade_comb_suffix {C : Finset α} (hC : 2 ≤ C.card) (p q : List α)
    (hq : Clade C (comb q)) : Clade C (comb (p ++ q)) := by
  induction p with
  | nil => simpa using hq
  | cons a p ih => exact (clade_comb_cons hC a (p ++ q)).mpr (Or.inr ih)

theorem no_clade_comb_tail {C : Finset α} (hC : 2 ≤ C.card) (p q : List α)
    (hq : q ≠ []) (hd : Disjoint C q.toFinset) : ¬Clade C (comb (p ++ q)) := by
  induction p with
  | nil =>
      intro h
      have hc : C ⊆ q.toFinset := by simpa using clade_subset h
      have he : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro x hx
        exact Finset.disjoint_left.mp hd hx (hc hx))
      simp [he] at hC
  | cons a p ih =>
      rw [List.cons_append, clade_comb_cons hC]
      rintro (h | h)
      · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil q hq
        have hzC : z ∈ C := by rw [h]; simp [hz]
        exact Finset.disjoint_left.mp hd hzC (by simpa using hz)
      · exact ih h

theorem clade_two_blocks_left {C : Finset α} (hC : 2 ≤ C.card) (a b : List α)
    (ha : a.toFinset ⊆ C) (hb : Disjoint C b.toFinset) :
    Clade C (comb (a ++ b)) ↔ a.toFinset = C ∧ b = [] := by
  constructor
  · intro h
    have he : b = [] := by
      by_contra hn
      exact no_clade_comb_tail hC a b hn hb h
    subst b
    refine ⟨Finset.Subset.antisymm ha ?_, rfl⟩
    simpa using clade_subset h
  · rintro ⟨ha, rfl⟩
    have hn : comb a ≠ Tree.empty := by
      intro he
      have hz := congrArg leaves he
      simp [ha, leaves] at hz
      simp [hz] at hC
    simpa [ha] using full_clade (comb a) hn

theorem clade_two_blocks_right {C : Finset α} (hC : 2 ≤ C.card) (a b : List α)
    (ha : a.toFinset ⊆ C) (hb : Disjoint C b.toFinset) :
    Clade C (comb (b ++ a)) ↔ a.toFinset = C := by
  constructor
  · intro h
    apply Finset.Subset.antisymm ha
    intro x hx
    have ht := clade_subset h hx
    simp only [leaves_comb, List.toFinset_append, Finset.mem_union] at ht
    rcases ht with ht | ht
    · exact False.elim (Finset.disjoint_left.mp hb hx ht)
    · exact ht
  · intro h
    apply clade_comb_suffix hC b a
    have hn : comb a ≠ Tree.empty := by
      intro he
      have hz := congrArg leaves he
      simp [h, leaves] at hz
      simp [hz] at hC
    simpa [h] using full_clade (comb a) hn

/-- The genuine phylogenetic event reduces to one isolated mask plus one subcube. -/
theorem bicomb_clade_rule (c d : List α) (b : α → Bool)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d) :
    Clade c.toFinset (bicomb c d b) ↔
      ((∀ x ∈ c, b x = true) ∧ (∀ x ∈ d, b x = false)) ∨
      (∀ x ∈ c, b x = false) := by
  have hcn : c.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hdis : Disjoint c.toFinset d.toFinset := by
    simpa only [Finset.disjoint_left, List.mem_toFinset, List.disjoint_left] using hcd
  have hdne : d.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil d hd
    exact ⟨x, by simpa using hx⟩
  have hroot : c.toFinset ≠ (c ++ d).toFinset := by
    intro he
    obtain ⟨x, hx⟩ := hdne
    exact Finset.disjoint_left.mp hdis
      (by rw [he]; simp only [List.toFinset_append]; exact Finset.mem_union_right _ hx) hx
  have hsub (f : α → Bool) : (c.filter f).toFinset ⊆ c.toFinset := by
    intro x hx; simpa only [List.mem_toFinset] using (List.mem_filter.mp
      (by simpa only [List.mem_toFinset] using hx)).1
  have hdf (f : α → Bool) : Disjoint c.toFinset (d.filter f).toFinset := by
    apply hdis.mono_right
    intro x hx
    simp only [List.mem_toFinset, List.mem_filter] at hx ⊢
    exact hx.1
  have heq (f : α → Bool) : (c.filter f).toFinset = c.toFinset ↔ ∀ x ∈ c, f x = true := by
    constructor
    · intro h x hx
      have hh : x ∈ (c.filter f).toFinset := by rw [h]; simpa using hx
      simpa only [List.mem_toFinset, List.mem_filter] using (List.mem_filter.mp
        (by simpa only [List.mem_toFinset] using hh)).2
    · intro h
      rw [List.filter_eq_self.mpr h]
  have hempty (f : α → Bool) : d.filter f = [] ↔ ∀ x ∈ d, f x = false := by
    simp [List.filter_eq_nil_iff]
  rw [bicomb, clade_join _ hcn]
  have hleaves := leaves_bicomb c d b
  simp only [bicomb, leaves_join] at hleaves
  rw [hleaves]
  simp only [hroot, false_or, List.filter_append]
  rw [clade_two_blocks_left hc _ _ (hsub b) (hdf b),
    clade_two_blocks_right hc _ _ (hsub (fun x => !(b x))) (hdf (fun x => !(b x))),
    heq, hempty, heq]
  simp

end Part1

section Part2
open scoped BigOperators
variable {α : Type u} [DecidableEq α] [Fintype α]

def flipEquiv (x : α) : (α → Bool) ≃ (α → Bool) where
  toFun := flip x
  invFun := flip x
  left_inv := flip_twice x
  right_inv := flip_twice x

@[simp] theorem factor_not (b : Bool) : factor (!b) = -factor b := by
  cases b <;> norm_num [factor]

theorem sign_cases (b : α → Bool) : sign b = 1 ∨ sign b = -1 := by
  have aux : ∀ s : Finset α,
      (∏ x ∈ s, factor (b x)) = 1 ∨ (∏ x ∈ s, factor (b x)) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
        rw [Finset.prod_insert hx]
        rcases ih with ih | ih <;> rw [ih] <;> cases hb : b x <;> norm_num [factor, hb]
  exact aux Finset.univ

@[simp] theorem sign_sq (b : α → Bool) : sign b * sign b = 1 := by
  rcases sign_cases b with h | h <;> rw [h] <;> norm_num

theorem sign_flip (x : α) (b : α → Bool) : sign (flip x b) = -sign b := by
  have he : ∏ y ∈ Finset.univ.erase x, factor (flip x b y) =
      ∏ y ∈ Finset.univ.erase x, factor (b y) := by
    apply Finset.prod_congr rfl
    intro y hy
    simp only [Finset.mem_erase] at hy
    simp [hy.1]
  unfold sign
  rw [← Finset.mul_prod_erase Finset.univ (fun y => factor (flip x b y))
    (Finset.mem_univ x),
    ← Finset.mul_prod_erase Finset.univ (fun y => factor (b y))
    (Finset.mem_univ x), he, flip_same, factor_not]
  ring

/-- Cancellation is applied to observations, not postulated for tree laws. -/
theorem signed_cancel (x : α) (f : (α → Bool) → ℝ)
    (hf : ∀ b, f (flip x b) = f b) : ∑ b, sign b * f b = 0 := by
  have he := (flipEquiv x).sum_comp (fun b => sign b * f b)
  change (∑ b, sign (flip x b) * f (flip x b)) = ∑ b, sign b * f b at he
  simp_rw [sign_flip, hf, neg_mul, Finset.sum_neg_distrib] at he
  linarith

theorem sign_sum_zero (x : α) : (∑ b : α → Bool, sign b) = 0 := by
  simpa using signed_cancel x (fun _ => 1) (by intro b; rfl)

theorem denominator_pos : 0 < denominator α := by
  exact pow_pos (by norm_num) _

theorem denominator_ne_zero : denominator α ≠ 0 := ne_of_gt denominator_pos

theorem mask_mass_nonneg (s : ℝ) (hs : s = 1 ∨ s = -1) (b : α → Bool) :
    0 ≤ maskMass s b := by
  apply div_nonneg _ (le_of_lt denominator_pos)
  rcases hs with rfl | rfl <;> rcases sign_cases b with h | h <;>
    rw [h] <;> norm_num

theorem mask_mass_sum (s : ℝ) (x : α) : (∑ b : α → Bool, maskMass s b) = 1 := by
  have hc : (Fintype.card (α → Bool) : ℝ) = denominator α := by
    simp [denominator, Fintype.card_fun]
  unfold maskMass
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sign_sum_zero x]
  simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [hc]
  exact div_self denominator_ne_zero

theorem mask_expectation_difference (s : ℝ) (f : (α → Bool) → ℝ) :
    maskExpectation s f - maskExpectation (-s) f =
      (2*s / denominator α) * ∑ b, sign b * f b := by
  unfold maskExpectation
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [maskMass]
  ring

theorem mask_expectation_bounds (s : ℝ) (hs : s = 1 ∨ s = -1) (x : α)
    (f : (α → Bool) → ℝ) (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) :
    0 ≤ maskExpectation s f ∧ maskExpectation s f ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun b _ => mul_nonneg (mask_mass_nonneg s hs b) (hf b).1)
  · calc
      maskExpectation s f ≤ ∑ b, maskMass s b * 1 :=
        Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hf b).2
          (mask_mass_nonneg s hs b))
      _ = 1 := by simpa using mask_mass_sum s x

theorem proper_restrictions_equal (c d : List α) (keep : α → Bool)
    (x : α) (hx : keep x = false) (s : ℝ) (f : Tree α → ℝ) :
    maskExpectation s (fun b => f (restrict keep (bicomb c d b))) =
      maskExpectation (-s) (fun b => f (restrict keep (bicomb c d b))) := by
  apply sub_eq_zero.mp
  rw [mask_expectation_difference, signed_cancel x]
  · ring
  · intro b
    rw [restrict_bicomb_flip c d b keep x hx]

theorem proper_joint_experiments_equal (c d : List α) (w : (α → Bool) → ℝ)
    (hw : ∀ keep, w keep ≠ 0 → ∃ x, keep x = false)
    (s : ℝ) (f : (α → Bool) → Tree α → ℝ) :
    observedExpectation c d w s f = observedExpectation c d w (-s) f := by
  apply Finset.sum_congr rfl
  intro keep _
  by_cases hk : w keep = 0
  · simp [hk]
  · obtain ⟨x, hx⟩ := hw keep hk
    rw [proper_restrictions_equal c d keep x hx s (f keep)]

theorem target_mask_rule (c d : List α) (b : α → Bool)
    (hcd : List.Disjoint c d) (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    ((∀ x ∈ c, b x = true) ∧ (∀ x ∈ d, b x = false)) ↔
      b = targetMask c.toFinset := by
  constructor
  · rintro ⟨hc, hd⟩
    funext x
    rcases hcover x with hx | hx
    · simp [targetMask, List.mem_toFinset.mpr hx, hc x hx]
    · have hn : x ∉ c := fun hc => hcd hc hx
      simp [targetMask, hn, hd x hx]
  · intro h
    subst b
    constructor
    · intro x hx; simp [targetMask, hx]
    · intro x hx
      have hn : x ∉ c := fun hc => hcd hc hx
      simp [targetMask, hn]

theorem clade_indicator_decomposition (c d : List α) (b : α → Bool)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    indicator (Clade c.toFinset (bicomb c d b)) =
      indicator (b = targetMask c.toFinset) + indicator (∀ x ∈ c, b x = false) := by
  simp only [indicator, bicomb_clade_rule c d b hc hd hcd, target_mask_rule c d b hcd hcover]
  have hcn : c.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hcn
  by_cases h : b = targetMask c.toFinset
  · subst b
    have hf : ¬∀ x ∈ c, targetMask c.toFinset x = false := by
      intro h
      have hh := h x (List.mem_toFinset.mp hx)
      simp [targetMask, hx] at hh
    simp [indicator, hf]
  · simp [indicator, h]

theorem signed_clade_sum (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    (∑ b : α → Bool, sign b * indicator (Clade c.toFinset (bicomb c d b))) =
      sign (targetMask c.toFinset) := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil d hd
  have hxc : x ∉ c := fun hc => hcd hc hx
  have hinv : ∀ b : α → Bool,
      indicator (∀ y ∈ c, flip x b y = false) = indicator (∀ y ∈ c, b y = false) := by
    intro b
    have he : (∀ y ∈ c, flip x b y = false) ↔ (∀ y ∈ c, b y = false) := by
      apply forall_congr'
      intro y
      apply forall_congr'
      intro hy
      have hyx : y ≠ x := by intro h; subst y; exact hxc hy
      rw [flip_other x y b hyx]
    simp [indicator, he]
  simp_rw [clade_indicator_decomposition c d _ hc hd hcd hcover, mul_add]
  have hz := signed_cancel x (fun b => indicator (∀ y ∈ c, b y = false)) hinv
  rw [Finset.sum_add_distrib, hz, add_zero]
  simp [indicator]

/-- Every prescribed nontrivial clade has an explicit nonzero ambiguity. -/
theorem clade_gap (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    cladeProbability c d (sign (targetMask c.toFinset)) -
      cladeProbability c d (-sign (targetMask c.toFinset)) = 2 / denominator α := by
  unfold cladeProbability
  rw [mask_expectation_difference, signed_clade_sum c d hc hd hcd hcover]
  have hs := sign_sq (targetMask c.toFinset)
  calc
    (2 * sign (targetMask c.toFinset) / denominator α) * sign (targetMask c.toFinset) =
        2 * (sign (targetMask c.toFinset) * sign (targetMask c.toFinset)) /
          denominator α := by ring
    _ = 2 / denominator α := by rw [hs]; ring

theorem clade_gap_pos (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) :
    cladeProbability c d (-sign (targetMask c.toFinset)) <
      cladeProbability c d (sign (targetMask c.toFinset)) := by
  have h := clade_gap c d hc hd hcd hcover
  have hp : (0 : ℝ) < 2 / denominator α := div_pos (by norm_num) denominator_pos
  linarith

end Part2

section Part3
open scoped BigOperators
variable {α : Type u} [DecidableEq α] [Fintype α]

/-- Every finite distribution on actual full-taxon valid rooted trees. Repeated
atoms and zero weights are permitted; thus this includes every ordinary law. -/
structure Law (α : Type u) [DecidableEq α] [Fintype α] where
  size : ℕ
  tree : Fin size → Tree α
  weight : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  valid : ∀ i, Valid (tree i)
  full : ∀ i, leaves (tree i) = Finset.univ

def Law.expect (P : Law α) (f : Tree α → ℝ) : ℝ :=
  ∑ i, P.weight i * f (P.tree i)

def Law.observe (P : Law α) (w : (α → Bool) → ℝ)
    (f : (α → Bool) → Tree α → ℝ) : ℝ :=
  ∑ keep, w keep * P.expect (fun t => f keep (restrict keep t))

def Identifiable (C : Finset α) (w : (α → Bool) → ℝ) : Prop :=
  ∀ P Q : Law α, (∀ f, P.observe w f = Q.observe w f) →
    P.expect (fun t => indicator (Clade C t)) =
      Q.expect (fun t => indicator (Clade C t))

noncomputable def Law.ofFunction {ι : Type v} [Fintype ι]
    (t : ι → Tree α) (p : ι → ℝ)
    (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hv : ∀ i, Valid (t i)) (hf : ∀ i, leaves (t i) = Finset.univ) : Law α where
  size := Fintype.card ι
  tree := fun j => t ((Fintype.equivFin ι).symm j)
  weight := fun j => p ((Fintype.equivFin ι).symm j)
  nonneg := fun j => hn _
  total := ((Fintype.equivFin ι).symm.sum_comp p).trans ht
  valid := fun j => hv _
  full := fun j => hf _

theorem Law.ofFunction_expect {ι : Type v} [Fintype ι]
    (t : ι → Tree α) (p : ι → ℝ)
    (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hv : ∀ i, Valid (t i)) (hf : ∀ i, leaves (t i) = Finset.univ)
    (f : Tree α → ℝ) :
    (Law.ofFunction t p hn ht hv hf).expect f = ∑ i, p i * f (t i) := by
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => p i * f (t i))

theorem Law.expect_congr (P : Law α) (f g : Tree α → ℝ)
    (h : ∀ t, Valid t → leaves t = Finset.univ → f t = g t) :
    P.expect f = P.expect g := by
  apply Finset.sum_congr rfl
  intro i _
  rw [h _ (P.valid i) (P.full i)]

theorem Law.expect_zero (P : Law α) : P.expect (fun _ => 0) = 0 := by
  simp [Law.expect]

/-- Selecting records with the full mask isolates the full-data expectation. -/
theorem Law.observe_full (P : Law α) (w : (α → Bool) → ℝ) (g : Tree α → ℝ) :
    P.observe w (fun keep t => if keep = (fun _ => true) then g t else 0) =
      w (fun _ => true) * P.expect g := by
  classical
  unfold Law.observe
  have he : ∀ keep : α → Bool,
      P.expect (fun t => if keep = (fun _ => true) then g (restrict keep t) else 0) =
        if keep = (fun _ => true) then P.expect g else 0 := by
    intro keep
    by_cases hk : keep = (fun _ => true)
    · subst keep
      simp only [if_pos rfl]
      apply P.expect_congr
      intro t hv _
      simp [restrict_all t hv]
    · simp [hk, Law.expect_zero]
  simp_rw [he, mul_ite, mul_zero]
  simp

theorem positive_full_mask_identifies (C : Finset α) (w : (α → Bool) → ℝ)
    (hw : w (fun _ => true) ≠ 0) : Identifiable C w := by
  intro P Q h
  have hh := h (fun keep t => if keep = (fun _ => true) then
    indicator (Clade C t) else 0)
  rw [P.observe_full, Q.observe_full] at hh
  exact mul_left_cancel₀ hw hh

noncomputable def parityLaw (c d : List α) (hn : (c ++ d).Nodup)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (x : α) (s : ℝ)
    (hs : s = 1 ∨ s = -1) : Law α :=
  Law.ofFunction (bicomb c d) (maskMass s)
    (mask_mass_nonneg s hs) (mask_mass_sum s x)
    (valid_bicomb c d hn) (by
      intro b
      rw [leaves_bicomb]
      ext y
      simp [hcover y])

theorem parityLaw_expect (c d : List α) (hn : (c ++ d).Nodup)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (x : α) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (f : Tree α → ℝ) :
    (parityLaw c d hn hcover x s hs).expect f =
      maskExpectation s (fun b => f (bicomb c d b)) := by
  apply Law.ofFunction_expect

theorem parityLaw_observe (c d : List α) (hn : (c ++ d).Nodup)
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (x : α) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (w : (α → Bool) → ℝ)
    (f : (α → Bool) → Tree α → ℝ) :
    (parityLaw c d hn hcover x s hs).observe w f =
      observedExpectation c d w s f := by
  unfold Law.observe observedExpectation
  apply Finset.sum_congr rfl
  intro keep _
  rw [parityLaw_expect]

/-- The complete occupancy boundary, for every prescribed nontrivial clade. -/
theorem complete_coverage_iff (c d : List α)
    (hn : (c ++ d).Nodup) (hc : 2 ≤ c.toFinset.card) (hd : d ≠ [])
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (w : (α → Bool) → ℝ) :
    Identifiable c.toFinset w ↔ w (fun _ => true) ≠ 0 := by
  constructor
  · intro hi hz
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil d hd
    have hcd : List.Disjoint c d := hn.disjoint
    let s := sign (targetMask c.toFinset)
    have hs : s = 1 ∨ s = -1 := sign_cases _
    have hns : -s = 1 ∨ -s = -1 := by
      rcases hs with hs | hs <;> simp [hs]
    let P := parityLaw c d hn hcover x s hs
    let Q := parityLaw c d hn hcover x (-s) hns
    have hw : ∀ keep, w keep ≠ 0 → ∃ y, keep y = false := by
      intro keep hk
      by_contra he
      have ha : keep = (fun _ => true) := by
        funext y
        have hy : keep y ≠ false := by intro h; exact he ⟨y,h⟩
        cases hy' : keep y <;> simp_all
      exact hk (ha ▸ hz)
    have ho : ∀ f, P.observe w f = Q.observe w f := by
      intro f
      rw [parityLaw_observe, parityLaw_observe]
      exact proper_joint_experiments_equal c d w hw s f
    have hp := hi P Q ho
    change P.expect _ = Q.expect _ at hp
    rw [parityLaw_expect, parityLaw_expect] at hp
    have hg := clade_gap_pos c d hc hd hcd hcover
    exact (ne_of_lt hg) hp.symm
  · exact positive_full_mask_identifies c.toFinset w

end Part3

section Part4
open scoped BigOperators
variable {α : Type u} [DecidableEq α] [Fintype α]

@[simp] theorem bernoulli_const (p : ℝ) (m : ℕ) (a : ℝ) :
    bernoulliExpectation p m (fun _ => a) = a := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [bernoulliExpectation, ih]; ring

theorem bernoulli_add (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) :
    bernoulliExpectation p m (fun k => f k + g k) =
      bernoulliExpectation p m f + bernoulliExpectation p m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [bernoulliExpectation, ih]; ring

theorem bernoulli_smul (p : ℝ) (m : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    bernoulliExpectation p m (fun k => a * f k) =
      a * bernoulliExpectation p m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [bernoulliExpectation, ih]; ring

theorem bernoulli_mono (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ)
    (f g : ℕ → ℝ) (h : ∀ k, f k ≤ g k) :
    bernoulliExpectation p m f ≤ bernoulliExpectation p m g := by
  induction m generalizing f g with
  | zero => exact h 0
  | succ m ih =>
      exact add_le_add (mul_le_mul_of_nonneg_left (ih f g h) (by linarith [hp.2]))
        (mul_le_mul_of_nonneg_left (ih _ _ (fun k => h (k+1))) hp.1)

theorem bernoulli_mean (p : ℝ) (m : ℕ) :
    bernoulliExpectation p m (fun k => (k : ℝ)) = m*p := by
  induction m with
  | zero => simp [bernoulliExpectation]
  | succ m ih =>
      have he : bernoulliExpectation p m (fun k => ((k+1 : ℕ) : ℝ)) = m*p+1 := by
        simp only [Nat.cast_add, Nat.cast_one]
        rw [bernoulli_add, ih, bernoulli_const]
      rw [bernoulliExpectation, ih, he]
      push_cast
      ring

theorem bernoulli_second (p : ℝ) (m : ℕ) :
    bernoulliExpectation p m (fun k => (k : ℝ)^2) = (m*p)^2+m*p*(1-p) := by
  induction m with
  | zero => simp [bernoulliExpectation]
  | succ m ih =>
      have he : (fun k : ℕ => ((k+1 : ℕ) : ℝ)^2) =
          (fun k : ℕ => (k : ℝ)^2 + 2*(k : ℝ) + 1) := by
        funext k; push_cast; ring
      rw [bernoulliExpectation, ih, he, bernoulli_add, bernoulli_add,
        bernoulli_smul, ih, bernoulli_mean, bernoulli_const]
      push_cast
      ring

theorem bernoulli_variance (p : ℝ) (m : ℕ) :
    bernoulliExpectation p m (fun k => ((k : ℝ)-m*p)^2) = m*p*(1-p) := by
  have he : (fun k : ℕ => ((k : ℝ)-m*p)^2) =
      (fun k : ℕ => (k : ℝ)^2 + (-2*m*p)*(k : ℝ) + (m*p)^2) := by
    funext k; ring
  rw [he, bernoulli_add, bernoulli_add, bernoulli_smul, bernoulli_second,
    bernoulli_mean, bernoulli_const]
  ring

/-- A direct finite Chebyshev calculation for a strict-majority bootstrap. -/
theorem majority_low_bound (m : ℕ) (hm : 0 < m) (p ε : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hε : 0 < ε) (hsep : p ≤ 1/2-ε) :
    majoritySupport m p ≤ 1/(4*m*ε^2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 < ((m : ℝ)*ε)^2 := sq_pos_of_pos (mul_pos hm' hε)
  have point : ∀ k : ℕ, (if m < 2*k then (1 : ℝ) else 0) ≤
      ((k : ℝ)-m*p)^2 / ((m : ℝ)*ε)^2 := by
    intro k
    by_cases h : m < 2*k
    · rw [if_pos h]
      apply (le_div_iff₀ hd).2
      have hk : (m : ℝ) < 2*(k : ℝ) := by exact_mod_cast h
      have hmp := mul_le_mul_of_nonneg_left hsep hm'.le
      have hg : m*ε ≤ (k : ℝ)-m*p := by nlinarith [hmp]
      have hs := (sq_le_sq₀ (le_of_lt (mul_pos hm' hε))
        (le_trans (le_of_lt (mul_pos hm' hε)) hg)).2 hg
      simpa using hs
    · rw [if_neg h]
      exact div_nonneg (sq_nonneg _) (le_of_lt hd)
  have hb := bernoulli_mono p hp m _ _ point
  have he : (fun k : ℕ => ((k : ℝ)-m*p)^2 / ((m : ℝ)*ε)^2) =
      (fun k : ℕ => (1/((m : ℝ)*ε)^2)*((k : ℝ)-m*p)^2) := by
    funext k; ring
  rw [he, bernoulli_smul, bernoulli_variance] at hb
  have hv : m*p*(1-p) ≤ m/4 := by
    have hpv : p*(1-p) ≤ (1 : ℝ)/4 := by nlinarith [sq_nonneg (p-1/2)]
    have hv0 := mul_le_mul_of_nonneg_left hpv hm'.le
    nlinarith [hv0]
  have heq : (1/((m : ℝ)*ε)^2)*(m/4) = 1/(4*m*ε^2) := by
    field_simp [ne_of_gt hm', ne_of_gt hε]
    <;> ring
  calc
    majoritySupport m p ≤ (1/((m : ℝ)*ε)^2)*(m*p*(1-p)) := hb
    _ ≤ (1/((m : ℝ)*ε)^2)*(m/4) :=
      mul_le_mul_of_nonneg_left hv (le_of_lt (one_div_pos.mpr hd))
    _ = _ := heq

theorem majority_high_bound (m : ℕ) (hm : 0 < m) (p ε : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hε : 0 < ε) (hsep : 1/2+ε ≤ p) :
    1-majoritySupport m p ≤ 1/(4*m*ε^2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 0 < ((m : ℝ)*ε)^2 := sq_pos_of_pos (mul_pos hm' hε)
  let f : ℕ → ℝ := fun k => if m < 2*k then 1 else 0
  have point : ∀ k : ℕ, 1-f k ≤
      ((k : ℝ)-m*p)^2 / ((m : ℝ)*ε)^2 := by
    intro k
    by_cases h : m < 2*k
    · simp only [f, if_pos h, sub_self]
      exact div_nonneg (sq_nonneg _) (le_of_lt hd)
    · simp only [f, if_neg h, sub_zero]
      apply (le_div_iff₀ hd).2
      have hk : 2*(k : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_not_gt h)
      have hmp := mul_le_mul_of_nonneg_left hsep hm'.le
      have hg : m*ε ≤ m*p-(k : ℝ) := by nlinarith [hmp]
      have hs := (sq_le_sq₀ (le_of_lt (mul_pos hm' hε))
        (le_trans (le_of_lt (mul_pos hm' hε)) hg)).2 hg
      nlinarith [hs]
  have hb := bernoulli_mono p hp m _ _ point
  have hf : bernoulliExpectation p m (fun k => 1-f k) =
      1-majoritySupport m p := by
    have he : (fun k => 1-f k) = (fun k => 1+(-1)*f k) := by funext k; ring
    rw [he, bernoulli_add, bernoulli_const, bernoulli_smul]
    change 1+(-1)*majoritySupport m p = _
    ring
  have he : (fun k : ℕ => ((k : ℝ)-m*p)^2 / ((m : ℝ)*ε)^2) =
      (fun k : ℕ => (1/((m : ℝ)*ε)^2)*((k : ℝ)-m*p)^2) := by
    funext k; ring
  rw [hf, he, bernoulli_smul, bernoulli_variance] at hb
  have hv : m*p*(1-p) ≤ m/4 := by
    have hpv : p*(1-p) ≤ (1 : ℝ)/4 := by nlinarith [sq_nonneg (p-1/2)]
    have hv0 := mul_le_mul_of_nonneg_left hpv hm'.le
    nlinarith [hv0]
  calc
    1-majoritySupport m p ≤ (1/((m : ℝ)*ε)^2)*(m*p*(1-p)) := hb
    _ ≤ (1/((m : ℝ)*ε)^2)*(m/4) :=
      mul_le_mul_of_nonneg_left hv (le_of_lt (one_div_pos.mpr hd))
    _ = 1/(4*m*ε^2) := by field_simp [ne_of_gt hm', ne_of_gt hε] <;> ring

noncomputable def Law.mix (P Q : Law α) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) : Law α :=
  Law.ofFunction (Sum.elim P.tree Q.tree)
    (Sum.elim (fun i => a*P.weight i) (fun j => (1-a)*Q.weight j))
    (by intro i; cases i with
        | inl i => exact mul_nonneg ha.1 (P.nonneg i)
        | inr i => exact mul_nonneg (by linarith [ha.2]) (Q.nonneg i))
    (by simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          ← Finset.mul_sum, P.total, Q.total]; ring)
    (by intro i; cases i with
        | inl i => exact P.valid i
        | inr i => exact Q.valid i)
    (by intro i; cases i with
        | inl i => exact P.full i
        | inr i => exact Q.full i)

theorem Law.mix_expect (P Q : Law α) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1)
    (f : Tree α → ℝ) :
    (P.mix Q a ha).expect f = a*P.expect f+(1-a)*Q.expect f := by
  rw [Law.mix, Law.ofFunction_expect]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  unfold Law.expect
  simp only [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem Law.mix_observe (P Q : Law α) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1)
    (w : (α → Bool) → ℝ) (f : (α → Bool) → Tree α → ℝ) :
    (P.mix Q a ha).observe w f = a*P.observe w f+(1-a)*Q.observe w f := by
  unfold Law.observe
  simp_rw [Law.mix_expect]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro keep _
  ring

/-- Two indistinguishable full-data laws can always be moved to opposite sides
of the majority threshold by adding the same valid tree mixture. -/
theorem center_gap (ph pl : ℝ) (hph : 0 ≤ ph ∧ ph ≤ 1)
    (hpl : 0 ≤ pl ∧ pl ≤ 1) (g : ℝ) (hg : ph-pl=g) :
    0 ≤ 1-(ph+pl)/2 ∧ 1-(ph+pl)/2 ≤ 1 ∧
    (ph+(1-(ph+pl)/2))/2 = 1/2+g/4 ∧
    (pl+(1-(ph+pl)/2))/2 = 1/2-g/4 := by
  constructor
  · linarith [hph.2,hpl.2]
  constructor
  · linarith [hph.1,hpl.1]
  constructor <;> linarith

end Part4

section Part5
open scoped BigOperators
variable {α : Type u} [DecidableEq α] [Fintype α]

noncomputable def Law.point (t : Tree α) (hv : Valid t)
    (hf : leaves t = Finset.univ) : Law α :=
  Law.ofFunction (ι := Unit) (fun _ => t) (fun _ => 1)
    (by intro i; norm_num) (by simp) (fun _ => hv) (fun _ => hf)

@[simp] theorem Law.point_expect (t : Tree α) (hv : Valid t)
    (hf : leaves t = Finset.univ) (f : Tree α → ℝ) :
    (Law.point t hv hf).expect f = f t := by
  rw [Law.point, Law.ofFunction_expect]
  simp

theorem Law.indicator_bounds (P : Law α) (C : Finset α) :
    0 ≤ P.expect (fun t => indicator (Clade C t)) ∧
      P.expect (fun t => indicator (Clade C t)) ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (P.nonneg i)
    simp only [indicator]
    split_ifs <;> norm_num
  · calc
      P.expect (fun t => indicator (Clade C t)) ≤ ∑ i, P.weight i * 1 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (P.nonneg i)
        simp only [indicator]
        split_ifs <;> norm_num
      _ = 1 := by simpa using P.total

theorem bicomb_false_has (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d) :
    Clade c.toFinset (bicomb c d (fun _ => false)) := by
  exact (bicomb_clade_rule c d _ hc hd hcd).2 (Or.inr (by simp))

theorem bicomb_true_lacks (c d : List α)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d) :
    ¬Clade c.toFinset (bicomb c d (fun _ => true)) := by
  rw [bicomb_clade_rule c d _ hc hd hcd]
  rintro (h | h)
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil d hd
    have he := h.2 x hx
    cases he
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < c.toFinset.card by omega)
    have he := h x (List.mem_toFinset.mp hx)
    cases he

/-- The indistinguishable pair can straddle 1/2, so ambiguity can change the
majority-consensus conclusion rather than merely a reported decimal. -/
theorem centered_witness (c d : List α)
    (hn : (c ++ d).Nodup) (hc : 2 ≤ c.toFinset.card) (hd : d ≠ [])
    (hcover : ∀ x, x ∈ c ∨ x ∈ d) (w : (α → Bool) → ℝ)
    (hw : w (fun _ => true) = 0) :
    ∃ P Q : Law α,
      (∀ f, P.observe w f = Q.observe w f) ∧
      P.expect (fun t => indicator (Clade c.toFinset t)) =
        1/2+1/(2*denominator α) ∧
      Q.expect (fun t => indicator (Clade c.toFinset t)) =
        1/2-1/(2*denominator α) := by
  classical
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil d hd
  have hcd : List.Disjoint c d := hn.disjoint
  let s := sign (targetMask c.toFinset)
  have hs : s = 1 ∨ s = -1 := sign_cases _
  have hns : -s = 1 ∨ -s = -1 := by rcases hs with h | h <;> simp [h]
  let A := parityLaw c d hn hcover x s hs
  let B := parityLaw c d hn hcover x (-s) hns
  let F : Tree α → ℝ := fun t => indicator (Clade c.toFinset t)
  let ph := A.expect F
  let pl := B.expect F
  have hg : ph-pl = 2/denominator α := by
    change A.expect F-B.expect F = _
    rw [parityLaw_expect, parityLaw_expect]
    exact clade_gap c d hc hd hcd hcover
  have hph : 0 ≤ ph ∧ ph ≤ 1 := A.indicator_bounds _
  have hpl : 0 ≤ pl ∧ pl ≤ 1 := B.indicator_bounds _
  obtain ⟨ha0,ha1,hhi,hlo⟩ := center_gap ph pl hph hpl (2/denominator α) hg
  have heps : (2/denominator α)/4 = 1/(2*denominator α) := by
    field_simp [denominator_ne_zero (α := α)]
    <;> ring
  rw [heps] at hhi hlo
  let a := 1-(ph+pl)/2
  have ha : 0 ≤ a ∧ a ≤ 1 := ⟨ha0,ha1⟩
  have hfull (b : α → Bool) : leaves (bicomb c d b) = Finset.univ := by
    rw [leaves_bicomb]
    ext y
    simp [hcover y]
  let Y := Law.point (bicomb c d (fun _ => false)) (valid_bicomb c d hn _) (hfull _)
  let N := Law.point (bicomb c d (fun _ => true)) (valid_bicomb c d hn _) (hfull _)
  let R := Y.mix N a ha
  have hR : R.expect F = a := by
    rw [Law.mix_expect, Law.point_expect, Law.point_expect]
    simp [F, indicator, bicomb_false_has c d hc hd hcd,
      bicomb_true_lacks c d hc hd hcd]
  have hh : (0 : ℝ) ≤ 1/2 ∧ (1 : ℝ)/2 ≤ 1 := by norm_num
  refine ⟨A.mix R (1/2) hh, B.mix R (1/2) hh, ?_, ?_, ?_⟩
  · intro f
    have he : A.observe w f = B.observe w f := by
      rw [parityLaw_observe, parityLaw_observe]
      apply proper_joint_experiments_equal c d w _ s f
      intro keep hk
      by_contra he
      have heq : keep = (fun _ => true) := by
        funext y
        have hy : keep y ≠ false := by intro h; exact he ⟨y,h⟩
        cases hy' : keep y <;> simp_all
      exact hk (heq ▸ hw)
    simp only [Law.mix_observe, he]
  · change (A.mix R (1/2) hh).expect F = _
    rw [Law.mix_expect, hR]
    change (1/2)*ph+(1-1/2)*a = _
    dsimp [a]
    linarith [hhi]
  · change (B.mix R (1/2) hh).expect F = _
    rw [Law.mix_expect, hR]
    change (1/2)*pl+(1-1/2)*a = _
    dsimp [a]
    linarith [hlo]

/-- Finite bootstrap separation; this concerns the explicitly defined
completion-then-majority procedure, not every possible bootstrap method. -/
theorem bootstrap_separation (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε)
    (hp : 0 ≤ 1/2-ε ∧ 1/2+ε ≤ 1) :
    majoritySupport m (1/2+ε) - majoritySupport m (1/2-ε) ≥
      1-1/(2*m*ε^2) := by
  have hl := majority_low_bound m hm (1/2-ε) ε
    ⟨hp.1,by linarith⟩ hε (le_refl _)
  have hh := majority_high_bound m hm (1/2+ε) ε
    ⟨by linarith,hp.2⟩ hε (le_refl _)
  have he : (1 : ℝ)/(2*m*ε^2) = 2*(1/(4*m*ε^2)) := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    field_simp [hm', ne_of_gt hε]
    <;> ring
  linarith

end Part5

end CompleteCoverageChallenge
