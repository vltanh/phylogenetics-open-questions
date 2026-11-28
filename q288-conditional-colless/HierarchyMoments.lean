import SubsetVariance

namespace ConditionalColless.Subsets
open Finset

/-- A polytomy's distinguishable child clades and their leaf counts. -/
structure Block where
  children : Finset ℕ
  weight : ℕ → ℕ
  positive : 0<children.card

abbrev Block.Atom (b : Block) := Refinements ∅ b.children

noncomputable instance (b : Block) : Fintype b.Atom :=
  Fintype.ofEquiv (Outcome (state b.weight b.children))
    (refinementEquiv ∅ b.children b.weight b.positive)

private theorem count_block (b : Block) : (Fintype.card b.Atom : ℚ)=N b.children.card := by
  rw [←mass_state b.weight b.children b.positive]
  unfold mass
  exact_mod_cast (Fintype.card_congr (refinementEquiv ∅ b.children b.weight b.positive)).symm

instance (b : Block) : Nonempty b.Atom := by
  apply Fintype.card_pos_iff.mp
  have h : 0<(Fintype.card b.Atom : ℚ) := (count_block b).symm ▸ N_pos b.positive
  exact_mod_cast h

noncomputable def average {α : Type} [Fintype α] (f : α→ℚ) : ℚ := (∑ a,f a)/Fintype.card α
noncomputable def var {α : Type} [Fintype α] (f : α→ℚ) := average (fun a=>(f a-average f)^2)

private theorem mean_block (b : Block) :
    average (fun t : b.Atom => colless b.weight t.val) =
      grouped b.children b.children (localToll b.weight)/N b.children.card := by
  rw [←subset_mean _ _ b.positive]
  let e := refinementEquiv ∅ b.children b.weight b.positive
  unfold average mean
  rw [←e.sum_comp (fun t : b.Atom=>colless b.weight t.val),count_block,←mass_state _ _ b.positive]
  congr 1
  apply sum_congr rfl
  intro x _
  exact (realizes ∅ b.weight b.children.card b.children b.positive (by omega) x).2.symm

private theorem variance_block (b : Block) :
    var (fun t : b.Atom => colless b.weight t.val) =
      grouped b.children b.children (localNoise b.weight)/N b.children.card :=
  subset_variance _ _ b.positive

private theorem average_prod {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α→ℚ) (g : β→ℚ) : average (fun x : α×β=>f x.1+g x.2)=average f+average g := by
  unfold average
  simp only [Fintype.sum_prod_type,sum_add_distrib,sum_const,nsmul_eq_mul,Fintype.card_prod,
    Nat.cast_mul,card_univ,←mul_sum]
  have ha : (Fintype.card α : ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card β : ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

private theorem centered_sum {α : Type} [Fintype α] [Nonempty α] (f : α→ℚ) :
    (∑ a,(f a - average f))=0 := by
  unfold average
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀,sub_self]
  exact_mod_cast Fintype.card_ne_zero

private theorem variance_prod {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α→ℚ) (g : β→ℚ) : var (fun x : α×β=>f x.1+g x.2)=var f+var g := by
  unfold var
  rw [average_prod]
  have expand (a : α) (b : β) :
      (f a+g b-(average f+average g))^2=(f a-average f)^2+(g b-average g)^2+
          2*(f a-average f)*(g b-average g) := by ring
  change (∑ p : α×β,(f p.1+g p.2-(average f+average g))^2)/(Fintype.card (α×β) : ℚ) =
    (∑ a,(f a-average f)^2)/Fintype.card α+(∑ b,(g b-average g)^2)/Fintype.card β
  simp only [Fintype.sum_prod_type,expand,sum_add_distrib,sum_const,nsmul_eq_mul,Fintype.card_prod,
    Nat.cast_mul,card_univ,←mul_sum,centered_sum,mul_zero,sum_const_zero,add_zero]
  have ha : (Fintype.card α : ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card β : ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

/-- Each atom independently resolves the child set of one hierarchy vertex. -/
def Config : List Block → Type
  | [] => Unit
  | b::bs => b.Atom × Config bs

noncomputable instance configFinite : (bs : List Block) → Fintype (Config bs)
  | [] => inferInstanceAs (Fintype Unit)
  | b::bs => haveI := configFinite bs; inferInstanceAs (Fintype (b.Atom × Config bs))

instance configNonempty : (bs : List Block) → Nonempty (Config bs)
  | [] => inferInstanceAs (Nonempty Unit)
  | b::bs => haveI := configNonempty bs; inferInstanceAs (Nonempty (b.Atom × Config bs))

def configScore : (bs : List Block) → Config bs → ℚ
  | [],_ => 0
  | b::bs,(t,r) => colless b.weight t.val+configScore bs r

/-- Exact hierarchy formula in the independent local-refinement coordinates,
using ordinary weighted Colless scores on actual unordered labelled topologies. -/
theorem hierarchy_moments (bs : List Block) :
    average (configScore bs) =
      (bs.map (fun b=>grouped b.children b.children (localToll b.weight)/N b.children.card)).sum ∧
    var (configScore bs) =
      (bs.map (fun b=>grouped b.children b.children (localNoise b.weight)/N b.children.card)).sum := by
  induction bs with
  | nil => simp [average,var,configScore,Config]
  | cons b bs ih =>
    constructor
    · change average (fun p : b.Atom × Config bs=>colless b.weight p.1.val+configScore bs p.2)=_
      rw [average_prod (fun t : b.Atom=>colless b.weight t.val) (configScore bs),mean_block,ih.1]; rfl
    · change var (fun p : b.Atom × Config bs=>colless b.weight p.1.val+configScore bs p.2)=_
      rw [variance_prod (fun t : b.Atom=>colless b.weight t.val) (configScore bs),variance_block,ih.2]; rfl


/-- Fully explicit mean and variance, expressed only in terms of child label sets,
their weights, squared differences and double factorials. -/
theorem explicit_hierarchy_moments (bs : List Block) :
    average (configScore bs) = (bs.map (fun b=>subsetMean b.weight b.children)).sum ∧
    var (configScore bs) = (bs.map (fun b=>
      grouped b.children b.children (subsetNoise b.weight)/N b.children.card)).sum := by
  simpa only [subsetMean,grouped_explicit] using hierarchy_moments bs

end ConditionalColless.Subsets
