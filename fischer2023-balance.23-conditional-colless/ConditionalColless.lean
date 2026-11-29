import Colless
import Mathlib.Tactic

/-! Uniform finite models for rooted resolutions. Each root choice specifies its actual
left child block and its two recursively resolved children. -/
namespace ConditionalColless
open Finset

inductive Binary
  | tip (x : ℕ)
  | fork (left right : Binary)
  deriving DecidableEq, Repr

inductive Model
  | tip (x : ℕ)
  | node (splits : Finset (Finset ℕ)) (toll : splits → ℚ) (left right : splits → Model)

def Outcome : Model → Type
  | .tip _ => Unit
  | .node s _ l r => Σ i : s, Outcome (l i) × Outcome (r i)

instance finiteOutcome : (g : Model) → Fintype (Outcome g)
  | .tip _ => inferInstanceAs (Fintype Unit)
  | .node s _ l r =>
    letI fl (i : s) := finiteOutcome (l i)
    letI fr (i : s) := finiteOutcome (r i)
    inferInstanceAs (Fintype (Σ i : s, Outcome (l i) × Outcome (r i)))

def tree : (g : Model) → Outcome g → Binary
  | .tip x, _ => .tip x
  | .node _ _ l r, ⟨i,a,b⟩ => .fork (tree (l i) a) (tree (r i) b)

def score : (g : Model) → Outcome g → ℚ
  | .tip _, _ => 0
  | .node _ t l r, ⟨i,a,b⟩ => score (l i) a + score (r i) b + t i

def mass (g : Model) : ℚ := Fintype.card (Outcome g)
def mean (g : Model) : ℚ := (∑ a, score g a) / mass g
def centered (g : Model) (x : Outcome g) := score g x - mean g

def jump (g l r : Model) (t : ℚ) := mean l + mean r + t - mean g

def energy : (g : Model) → Outcome g → ℚ
  | .tip _, _ => 0
  | .node s t l r, ⟨i,a,b⟩ => energy (l i) a + energy (r i) b +
      jump (.node s t l r) (l i) (r i) (t i) ^ 2

theorem centered_zero (g : Model) : (∑ a, centered g a) = 0 := by
  classical
  simp only [centered,Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  by_cases h : Fintype.card (Outcome g) = 0
  · letI : IsEmpty (Outcome g) := Fintype.card_eq_zero_iff.mp h
    simp [h]
  · unfold mean mass
    field_simp [show (Fintype.card (Outcome g):ℚ)≠0 by exact_mod_cast h]

private theorem square_product {α β : Type} [Fintype α] [Fintype β] (u : α → ℚ) (v : β → ℚ)
    (c : ℚ) (hu : ∑ x,u x=0) (hv : ∑ y,v y=0) :
    (∑ xy : α×β,(u xy.1+v xy.2+c)^2) = ∑ xy : α×β, ((u xy.1)^2+(v xy.2)^2+c^2) := by
  have ex (x : α) (y : β) : (u x+v y+c)^2 = (u x)^2+(v y)^2+c^2+
      (c*2)*u x + (2*u x+2*c)*v y := by ring
  simp only [Fintype.sum_prod_type, ex, sum_add_distrib, ← mul_sum,hv,mul_zero,sum_const,
    card_univ,nsmul_eq_mul, ← mul_assoc,hu,add_zero]

private theorem shift_product {α β : Type} [Fintype α] [Fintype β]
    (a a' : α → ℚ) (b b' : β → ℚ) (t : ℚ)
    (ha : ∑ x,a x = ∑ x,a' x) (hb : ∑ x,b x = ∑ x,b' x) :
    (∑ xy : α×β, (a xy.1 + b xy.2 + t)) =
      ∑ xy : α×β, (a' xy.1 + b' xy.2 + t) := by
  simp only [Fintype.sum_prod_type, sum_add_distrib,sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum,ha,hb]

/-- Orthogonality of the split residuals on the complete space of sampled trees. -/
theorem total_energy (g : Model) :
    (∑ x, (centered g x)^2) = ∑ x, energy g x := by
  induction g with
  | tip x => simp [centered,score,mean,mass,energy,Outcome]
  | node s t l r il ir =>
    let g := Model.node s t l r
    change (∑ x : Σ i : s, Outcome (l i) × Outcome (r i), (centered g x)^2) =
      ∑ x : Σ i : s, Outcome (l i) × Outcome (r i), energy g x
    simp only [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    let d := jump g (l i) (r i) (t i)
    have ex (a : Outcome (l i) × Outcome (r i)) : centered g ⟨i,a⟩ =
        centered (l i) a.1 + centered (r i) a.2 + d := by
      rcases a with ⟨x,y⟩
      simp [g,centered,score,d,jump]; ring
    calc
      _ = ∑ a : Outcome (l i) × Outcome (r i),
          (centered (l i) a.1 + centered (r i) a.2 + d)^2 := by simp only [ex]
      _ = ∑ a : Outcome (l i) × Outcome (r i), ((centered (l i) a.1)^2 + (centered (r i) a.2)^2 + d^2) :=
        square_product _ _ d (centered_zero _) (centered_zero _)
      _ = _ := shift_product _ _ _ _ (d^2) (il i) (ir i)

def correctionSum : Model → ℚ
  | .tip _ => 0
  | .node s t l r => ∑ i : s, (mass (r i)*correctionSum (l i) +
      mass (l i)*correctionSum (r i) +
      (mass (l i)*mass (r i))*jump (.node s t l r) (l i) (r i) (t i)^2)

private theorem sum_energy (g : Model) : (∑ x, energy g x) = correctionSum g := by
  induction g with
  | tip x => simp [Outcome,energy,correctionSum]
  | node s t l r il ir =>
    change (∑ x : Σ i : s, Outcome (l i) × Outcome (r i), _) = _
    rw [Fintype.sum_sigma,correctionSum]
    apply sum_congr rfl
    intro i _
    simp only [Fintype.sum_prod_type,energy,sum_add_distrib,sum_const,card_univ,
      nsmul_eq_mul, ← mul_sum,il,ir,mass,Fintype.card_prod,Nat.cast_mul]

def variance (g : Model) : ℚ := (∑ a,(centered g a)^2)/mass g

theorem variance_split_sum (g : Model) : variance g = correctionSum g/mass g := by
  rw [variance,total_energy,sum_energy]

/-- Uniform outcome counts and means can be propagated from child blocks without
enumerating the trees in the full model. -/
theorem mass_node (s : Finset (Finset ℕ)) (t : s → ℚ) (l r : s → Model) :
    mass (.node s t l r) = ∑ i : s, mass (l i) * mass (r i) := by
  change (Fintype.card (Σ i : s, Outcome (l i) × Outcome (r i)) : ℚ) = _
  simp [Fintype.card_sigma,Fintype.card_prod,mass]

private theorem total_mean (g : Model) : (∑ x, score g x) = mass g * mean g := by
  have h := centered_zero g
  simp only [centered,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  exact sub_eq_zero.mp h

theorem mean_node (s : Finset (Finset ℕ)) (t : s → ℚ) (l r : s → Model) :
    mean (.node s t l r) =
      (∑ i : s, mass (l i)*mass (r i)*(mean (l i)+mean (r i)+t i)) /
        mass (.node s t l r) := by
  unfold mean
  congr 1
  change (∑ x : Σ i : s, Outcome (l i) × Outcome (r i), score (.node s t l r) x) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  change _ = mass (l i)*mass (r i)*(mean (l i)+mean (r i)+t i)
  simp only [Fintype.sum_prod_type,score,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,total_mean,Fintype.card_prod,Nat.cast_mul,mass]
  ring

theorem correction_nonnegative (g : Model) : 0 ≤ correctionSum g := by
  rw [← sum_energy,← total_energy]
  exact sum_nonneg (fun _ _=>sq_nonneg _)

/-- Independent local resolutions contribute their variances additively, even in
the presence of a deterministic ancestral split toll. -/
theorem independent_components (l r : Model) [Nonempty (Outcome l)] [Nonempty (Outcome r)] (t : ℚ) :
    let cost := fun z : Outcome l × Outcome r => score l z.1 + score r z.2 + t
    let m := (∑ z,cost z)/(mass l*mass r)
    m = mean l+mean r+t ∧
      (∑ z,(cost z-m)^2)/(mass l*mass r) = variance l+variance r := by
  let h (z : Outcome l × Outcome r) := score l z.1+score r z.2+t
  have hl : mass l ≠ 0 := by unfold mass; positivity
  have hr : mass r ≠ 0 := by unfold mass; positivity
  have hm : (∑ z,h z)/(mass l*mass r)= mean l+mean r+t := by
    apply (div_eq_iff (mul_ne_zero hl hr)).mpr
    simp only [h,Fintype.sum_prod_type,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← mul_sum,total_mean,Fintype.card_prod,Nat.cast_mul,mass]
    ring
  refine ⟨hm,?_⟩
  change (∑ z,(h z-(∑ a,h a)/(mass l*mass r))^2)/(mass l*mass r)=_
  rw [hm]
  have idd (z : Outcome l × Outcome r) : h z-(mean l+mean r+t)=centered l z.1+centered r z.2+0 := by
    unfold h centered; ring
  simp_rw [idd]
  rw [square_product _ _ _ (centered_zero l) (centered_zero r)]
  simp only [zero_pow (by decide : 2≠0),add_zero,Fintype.sum_prod_type,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul, ← mul_sum]
  change (mass r*(∑ x,(centered l x)^2)+mass l*(∑ y,(centered r y)^2))/(mass l*mass r)=_
  unfold variance
  field_simp
  ring

/-- A prescribed clade proper in the current block must stay in one root child. -/
def rootSplits (required : Finset (Finset ℕ)) (D : Finset ℕ) : Finset (Finset ℕ) :=
  D.powerset.filter fun A => A.Nonempty ∧ (D\A).Nonempty ∧ A.min = D.min ∧
    ∀ C ∈ required, C ⊂ D → C ⊆ A ∨ C ⊆ D\A

def weight (w : ℕ → ℕ) (s : Finset ℕ) : ℚ := ∑ a ∈ s, (w a : ℚ)

def representative (D : Finset ℕ) := if h : D.Nonempty then D.min' h else 0

def build (required : Finset (Finset ℕ)) (w : ℕ → ℕ) : ℕ → Finset ℕ → Model
  | 0, D => .tip (representative D)
  | k+1, D =>
    if D.card ≤ 1 then .tip (representative D) else
      .node (rootSplits required D) (fun A => |weight w A - weight w (D\A)|)
        (fun A => build required w k A) (fun A => build required w k (D\A))

def labels : Binary → Finset ℕ
  | .tip x => {x}
  | .fork a b => labels a ∪ labels b

def colless (w : ℕ → ℕ) : Binary → ℚ
  | .tip _ => 0
  | .fork a b => colless w a + colless w b + |weight w (labels a) - weight w (labels b)|

/-- Canonical unordered labelled refinements described by child blocks. -/
def Valid (required : Finset (Finset ℕ)) : Finset ℕ → Binary → Prop
  | D, .tip x => D = {x}
  | D, .fork l r => ∃ A ∈ rootSplits required D, Valid required A l ∧ Valid required (D\A) r

private theorem split_bounds {K : Finset (Finset ℕ)} {D A : Finset ℕ} (h : A ∈ rootSplits K D) :
    A ⊆ D ∧ 0 < A.card ∧ A.card < D.card ∧ 0 < (D\A).card ∧ (D\A).card < D.card := by
  obtain ⟨sub,a,b,_⟩ := mem_filter.mp h
  have a' := card_pos.mpr a
  have b' := card_pos.mpr b
  have s := mem_powerset.mp sub
  have hsz := card_sdiff_add_card_eq_card s
  exact ⟨s,a',by omega,b',by omega⟩

private theorem singleton_rep {D : Finset ℕ} (h : D.card = 1) : D = {representative D} := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp h
  simp [representative]

theorem valid_labels {K : Finset (Finset ℕ)} {D : Finset ℕ} {t : Binary} (ok : Valid K D t) :
    labels t = D := by
  induction t generalizing D with
  | tip x => exact ok.symm
  | fork l r il ir =>
    obtain ⟨A,hA,hl,hr⟩ := ok
    rw [labels,il hl,ir hr,union_sdiff_of_subset (split_bounds hA).1]

/-- Every output of the recursive finite law has its prescribed labels and the
ordinary Colless path score, with optional integer weights on atomic child blocks. -/
theorem realizes (K : Finset (Finset ℕ)) (w : ℕ → ℕ) (k : ℕ) (D : Finset ℕ)
    (hn : 0<D.card) (cap : D.card≤k+1) (x : Outcome (build K w k D)) :
    Valid K D (tree _ x) ∧ score _ x = colless w (tree _ x) := by
  induction k generalizing D with
  | zero =>
    exact ⟨singleton_rep (by omega),rfl⟩
  | succ k ih =>
    by_cases h : D.card ≤ 1
    · revert x
      simp only [build]
      rw [if_pos h]
      intro x
      exact ⟨singleton_rep (by omega),rfl⟩
    · revert x
      simp only [build]
      rw [if_neg h]
      intro x
      rcases x with ⟨i,a,b⟩
      have bounds := split_bounds i.property
      obtain ⟨va,sa⟩ := ih _ bounds.2.1 (by omega) a
      obtain ⟨vb,sb⟩ := ih _ bounds.2.2.2.1 (by omega) b
      refine ⟨⟨i,i.property,va,vb⟩,?_⟩
      simp only [score,tree,colless,sa,sb,valid_labels va,valid_labels vb]

/-- Each binary refinement has an outcome under its canonical least-label orientation. -/
theorem complete (K : Finset (Finset ℕ)) (w : ℕ → ℕ) (k : ℕ) (D : Finset ℕ)
    (cap : D.card≤k+1) (t : Binary) (ok : Valid K D t) :
    ∃ x : Outcome (build K w k D), tree _ x = t := by
  induction k generalizing D t with
  | zero =>
    cases t with
    | tip x => change D={x} at ok; subst D; exact ⟨(),by simp [build,tree,representative]⟩
    | fork l r =>
      obtain ⟨A,hA,_,_⟩ := ok
      have h := split_bounds hA
      omega
  | succ k ih =>
    cases t with
    | tip x =>
      change D={x} at ok; subst D
      simp [build,tree,representative,Outcome]
    | fork l r =>
      obtain ⟨A,hA,hl,hr⟩ := ok
      have b := split_bounds hA
      have big : ¬D.card≤1 := by omega
      obtain ⟨a,ha⟩ := ih A (by omega) l hl
      obtain ⟨q,hq⟩ := ih (D\A) (by omega) r hr
      simp only [build]
      rw [if_neg big]
      exact ⟨⟨⟨A,hA⟩,a,q⟩,by simp [tree,ha,hq]⟩

/-- Canonical splits and disjoint label blocks prevent duplicate outcomes. -/
theorem unique (K : Finset (Finset ℕ)) (w : ℕ → ℕ) (k : ℕ) (D : Finset ℕ)
    (cap : D.card≤k+1) : Function.Injective (tree (build K w k D)) := by
  induction k generalizing D with
  | zero => simp only [build]; exact fun (x y : Unit) _ => Subsingleton.elim x y
  | succ k ih =>
    simp only [build]
    by_cases h : D.card ≤ 1
    · rw [if_pos h]; exact fun (x y : Unit) _=> Subsingleton.elim x y
    · rw [if_neg h]
      rintro ⟨i,a,b⟩ ⟨j,c,d⟩ eq
      obtain ⟨hel,her⟩ := Binary.fork.inj eq
      have bi := split_bounds i.property
      have bj := split_bounds j.property
      have li := (realizes K w k i bi.2.1 (by omega) a).1
      have lj := (realizes K w k j bj.2.1 (by omega) c).1
      have ij : i=j := Subtype.ext ((valid_labels li).symm.trans ((congrArg labels hel).trans (valid_labels lj)))
      subst j
      obtain rfl := ih i (by omega) hel
      obtain rfl := ih (D\i) (by omega) her
      rfl

/-- A clade may occur at the root or recursively in either child. -/
def displays (C : Finset ℕ) : Binary → Prop
  | .tip x => C={x}
  | .fork l r => C=labels (.fork l r) ∨ displays C l ∨ displays C r

private theorem display_subset {C : Finset ℕ} {t : Binary} (h : displays C t) : C ⊆ labels t := by
  induction t with
  | tip x => exact h.le
  | fork l r il ir =>
    rcases h with h|h|h
    · exact h.le
    · exact (il h).trans subset_union_left
    · exact (ir h).trans subset_union_right

theorem valid_iff (K : Finset (Finset ℕ)) (D : Finset ℕ) (t : Binary) :
    Valid K D t ↔ Valid ∅ D t ∧ ∀ C∈K, C.Nonempty → C⊆D → displays C t := by
  induction t generalizing D with
  | tip x =>
    change D={x} ↔ D={x} ∧ _
    constructor
    · rintro rfl
      refine ⟨rfl,fun C _ hn sub => ?_⟩
      obtain ⟨a,ha⟩ := hn
      have ax := Finset.mem_singleton.mp (sub ha)
      subst a
      exact Subset.antisymm sub (singleton_subset_iff.mpr ha)
    · exact And.left
  | fork l r il ir =>
    constructor
    · rintro ⟨A,hA,hl,hr⟩
      obtain ⟨base,nonempty,other,orientation,keep⟩ := mem_filter.mp hA
      obtain ⟨ll,dl⟩ := (il A).mp hl
      obtain ⟨rr,dr⟩ := (ir (D\A)).mp hr
      have sub := mem_powerset.mp base
      have reduced : A∈rootSplits ∅ D := mem_filter.mpr
        ⟨base,nonempty,other,orientation,by simp⟩
      have plain : Valid ∅ D (.fork l r) := ⟨A,reduced,ll,rr⟩
      refine ⟨plain,?_⟩
      intro C ck cn cd
      by_cases eq : C=D
      · exact .inl (eq.trans (valid_labels plain).symm)
      · rcases keep C ck (Finset.ssubset_iff_subset_ne.mpr ⟨cd,eq⟩) with h|h
        · exact .inr (.inl (dl C ck cn h))
        · exact .inr (.inr (dr C ck cn h))
    · rintro ⟨plain,all⟩
      obtain ⟨A,hA,hl,hr⟩ := plain
      obtain ⟨base,nonempty,other,orientation,_⟩ := mem_filter.mp hA
      have sub := mem_powerset.mp base
      have lab : labels (.fork l r)=D := valid_labels (K:=∅) ⟨A,hA,hl,hr⟩
      have leftlab := valid_labels hl
      have rightlab := valid_labels hr
      have keep : A∈rootSplits K D := by
        apply mem_filter.mpr
        refine ⟨base,nonempty,other,orientation,?_⟩
        intro C ck proper
        by_cases h : C.Nonempty
        · rcases all C ck h proper.subset with e|e|e
          · exact False.elim (proper.ne (e.trans lab))
          · exact .inl (leftlab ▸ display_subset e)
          · exact .inr (rightlab ▸ display_subset e)
        · simp only [not_nonempty_iff_eq_empty] at h; simp [h]
      refine ⟨A,keep,(il A).mpr ⟨hl,?_⟩,(ir (D\A)).mpr ⟨hr,?_⟩⟩
      · intro C ck cn ca
        obtain ⟨b,hb⟩ := cn
        rcases all C ck ⟨b,hb⟩ (ca.trans sub) with e|e|e
        · have da : D⊆A := e.trans lab ▸ ca
          obtain ⟨v,hv⟩ := other
          exact False.elim ((mem_sdiff.mp hv).2 (da (mem_sdiff.mp hv).1))
        · exact e
        · have br : b∈D\A := rightlab ▸ display_subset e hb
          exact False.elim ((mem_sdiff.mp br).2 (ca hb))
      · intro C ck cn cb
        obtain ⟨b,hb⟩ := cn
        rcases all C ck ⟨b,hb⟩ (cb.trans sdiff_subset) with e|e|e
        · have ds : D ⊆ D\A := e.trans lab ▸ cb
          obtain ⟨v,hv⟩ := nonempty
          exact False.elim ((mem_sdiff.mp (ds (sub hv))).2 hv)
        · have bl : b∈A := leftlab ▸ display_subset e hb
          exact False.elim ((mem_sdiff.mp (cb hb)).2 bl)
        · exact e

/-- Binary trees on D, canonically oriented, satisfying exactly the required clade constraints. -/
abbrev Refinements (K : Finset (Finset ℕ)) (D : Finset ℕ) :=
  {t : Binary // Valid ∅ D t ∧ ∀ C∈K, C.Nonempty → C⊆D → displays C t}

noncomputable def refinementEquiv (K : Finset (Finset ℕ)) (D : Finset ℕ) (w : ℕ → ℕ)
    (hd : 0<D.card) : Outcome (build K w D.card D) ≃ Refinements K D :=
  Equiv.ofBijective (fun x => ⟨tree _ x,
    (valid_iff K D _).mp (realizes K w D.card D hd (by omega) x).1⟩) <| by
    constructor
    · rintro a b eq
      exact unique K w D.card D (by omega) (congrArg Subtype.val eq)
    · rintro ⟨t,ht⟩
      obtain ⟨x,hx⟩ := complete K w D.card D (by omega) t ((valid_iff K D t).mpr ht)
      exact ⟨x,Subtype.ext hx⟩

/-- The score distribution on compatible binary trees, with one uniform atom per
unordered labelled topology. -/
theorem conditional_variance (K : Finset (Finset ℕ)) (D : Finset ℕ) (w : ℕ → ℕ)
    (hd : 0<D.card) :
    let g := build K w D.card D
    letI := Fintype.ofEquiv (Outcome g) (refinementEquiv K D w hd)
    let m := (∑ t : Refinements K D, colless w t.val)/(Fintype.card (Refinements K D) : ℚ)
    (∑ t : Refinements K D, (colless w t.val-m)^2)/(Fintype.card (Refinements K D) : ℚ) =
      correctionSum g/mass g := by
  let g := build K w D.card D
  let e := refinementEquiv K D w hd
  letI := Fintype.ofEquiv (Outcome g) e
  have size : (Fintype.card (Refinements K D) : ℚ) = mass g := by
    unfold mass
    exact_mod_cast (Fintype.card_congr e).symm
  have same (x : Outcome g) : colless w (e x).val = score g x :=
    (realizes K w D.card D hd (by omega) x).2.symm
  have ave : (∑ t : Refinements K D, colless w t.val) / (Fintype.card (Refinements K D) : ℚ) = mean g := by
    rw [← e.sum_comp (fun t => colless w t.val),size]
    simp only [same,mean]
    congr 2
  change (∑ t : Refinements K D, (colless w t.val-_)^2)/(Fintype.card (Refinements K D) : ℚ) = _
  rw [ave,size,← e.sum_comp (fun t => (colless w t.val-mean g)^2)]
  simpa only [same] using variance_split_sum g

/-- Conditional variance vanishes precisely when every compatible labelled binary
refinement has the same Colless score (for a nonempty conditioning event). -/
theorem variance_zero_iff (g : Model) [Nonempty (Outcome g)] :
    variance g = 0 ↔ ∀ a b : Outcome g, score g a = score g b := by
  classical
  have hm : mass g ≠ 0 := by unfold mass; positivity
  constructor
  · intro zero a b
    have v : (∑ x, (centered g x)^2)=0 := (div_eq_zero_iff.mp zero).resolve_right hm
    have cz (x : Outcome g) : (centered g x)^2=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _=>sq_nonneg (centered g x))).mp v x (mem_univ _)
    have ea := cz a
    have eb := cz b
    unfold centered at ea eb
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ea)).trans (sub_eq_zero.mp (sq_eq_zero_iff.mp eb)).symm
  · intro constant
    let a := Classical.choice (inferInstance : Nonempty (Outcome g))
    have hm' : mean g = score g a := by
      unfold mean
      have cs : (∑ x,score g x)= ∑ _x : Outcome g,score g a :=
        sum_congr rfl (fun x _=>constant x a)
      rw [cs,sum_const,card_univ,nsmul_eq_mul]
      unfold mass at hm ⊢
      field_simp
    have z (x : Outcome g) : centered g x = 0 := by rw [centered,hm',constant x a,sub_self]
    simp [variance,z]

/-- Exact scores of the three resolutions on sorted positive block weights. -/
theorem ternary_scores (a b c : ℚ) (ha : 0<a) (hab : a≤b) (hbc : b≤c) :
    |a-(b+c)|+|b-c| = 2*c-a ∧
    |b-(a+c)|+|a-c| = 2*c-b ∧
    |c-(a+b)|+|a-b| = |c-(a+b)|+b-a := by
  rw [abs_of_nonpos (by linarith : a-(b+c)≤0),abs_of_nonpos (by linarith : b-c≤0),
    abs_of_nonpos (by linarith : b-(a+c)≤0),abs_of_nonpos (by linarith : a-c≤0),
    abs_of_nonpos (by linarith : a-b≤0)]
  exact ⟨by ring,by ring,by ring⟩

theorem ternary_equal_iff (a b c : ℚ) (ha : 0<a) (hab : a≤b) (hbc : b≤c) :
    (2*c-a=2*c-b ∧ 2*c-b=|c-(a+b)|+b-a) ↔ a=b ∧ b=c := by
  constructor
  · rintro ⟨x,y⟩
    have ab : a=b := by linarith
    refine ⟨ab,?_⟩
    rcases le_total (c-(a+b)) 0 with h|h
    · rw [abs_of_nonpos h] at y; linarith
    · rw [abs_of_nonneg h] at y; linarith
  · rintro ⟨rfl,rfl⟩
    rw [abs_of_nonpos (by linarith : a-(a+a)≤0)]
    constructor <;> ring

/-- The unconditioned single-polytomy case of the dedicated finite variance question. -/
theorem ordinary_variance (n : ℕ) :
    Colless.pdaAverage n (fun x => (x - Colless.mu n)^2) =
    (∑ p ∈ antidiagonal n, Colless.B p.1*Colless.noise p.2) / Colless.K n := by
  exact Colless.pda_variance n

end ConditionalColless
