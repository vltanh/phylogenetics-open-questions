import Mathlib

/-!
Scope bounds for the concrete family-factor compiler.  This module contains
only finite sets: the elimination library separately proves that these are
exactly the scopes of its numerical messages.  No numerical score is assumed.
-/
namespace ReticulateDP
namespace ScopeBounds

variable {V : Type*} [DecidableEq V]

def family (children : V → Finset V) (p : V) : Finset V := insert p (children p)

def scopeUnion : List (Finset V) → Finset V
  | [] => ∅
  | s :: ss => s ∪ scopeUnion ss

def scopeBag (x : V) (ss : List (Finset V)) : Finset V :=
  insert x (scopeUnion (ss.filter (fun s => x ∈ s)))

def scopeStep (x : V) (ss : List (Finset V)) : List (Finset V) :=
  ss.filter (fun s => x ∉ s) ++ [(scopeBag x ss).erase x]

theorem mem_scopeUnion (z : V) (ss : List (Finset V)) :
    z ∈ scopeUnion ss ↔ ∃ s ∈ ss, z ∈ s := by
  induction ss with
  | nil => simp [scopeUnion]
  | cons s ss ih => simp [scopeUnion, ih]

theorem mem_scopeBag (z x : V) (ss : List (Finset V)) :
    z ∈ scopeBag x ss ↔ z = x ∨ ∃ s ∈ ss, x ∈ s ∧ z ∈ s := by
  simp only [scopeBag, Finset.mem_insert, mem_scopeUnion, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨s,⟨hs,hx⟩,hz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s,hs,hx,hz⟩
  · rintro (h | ⟨s,hs,hx,hz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s,⟨hs,hx⟩,hz⟩

/-- Every retained factor belongs either to the reticulation boundary, or
to one live original family enlarged by that boundary. -/
def Controlled (R A : Finset V) (children : V → Finset V)
    (ss : List (Finset V)) : Prop :=
  ∀ s ∈ ss, s ⊆ R ∨ ∃ p ∈ A, s ⊆ R ∪ (family children p ∩ A)

def UniqueParents (R : Finset V) (children : V → Finset V) : Prop :=
  ∀ x, x ∉ R → ∀ p q, x ∈ children p → x ∈ children q → p = q

def NoLoops (children : V → Finset V) : Prop := ∀ p, p ∉ children p

theorem controlled_live {R A : Finset V} {children : V → Finset V}
    {ss : List (Finset V)} (hR : R ⊆ A) (hc : Controlled R A children ss)
    {s : Finset V} (hs : s ∈ ss) : s ⊆ A := by
  intro z hz
  rcases hc s hs with hr | ⟨p,hp,hf⟩
  · exact hR (hr hz)
  · rcases Finset.mem_union.mp (hf hz) with hr | ha
    · exact hR hr
    · exact (Finset.mem_inter.mp ha).2

theorem bag_live {R A : Finset V} {children : V → Finset V}
    {ss : List (Finset V)} {x : V} (hR : R ⊆ A)
    (hc : Controlled R A children ss) (hx : x ∈ A) : scopeBag x ss ⊆ A := by
  intro z hz
  rcases (mem_scopeBag z x ss).1 hz with rfl | ⟨s,hs,_,hz⟩
  · exact hx
  · exact controlled_live hR hc hs hz

/-- At a bottom-up elimination, a factor owned by x has no live child
outside the fixed reticulation boundary. -/
theorem own_family_small {R A s : Finset V} {children : V → Finset V} {x : V}
    (hchild : ∀ y ∈ children x, y ∈ A → y ∈ R)
    (hs : s ⊆ R ∪ (family children x ∩ A)) : s ⊆ insert x R := by
  intro z hz
  rcases Finset.mem_union.mp (hs hz) with hr | ha
  · exact Finset.mem_insert_of_mem hr
  · rcases Finset.mem_inter.mp ha with ⟨hf,hlive⟩
    rcases Finset.mem_insert.mp hf with rfl | hch
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hchild z hch hlive)

theorem bag_with_parent {R A : Finset V} {children : V → Finset V}
    {ss : List (Finset V)} {x p : V}
    (hc : Controlled R A children ss) (hxR : x ∉ R)
    (hu : UniqueParents R children) (hp : x ∈ children p)
    (hchild : ∀ y ∈ children x, y ∈ A → y ∈ R) :
    scopeBag x ss ⊆ R ∪ family children p := by
  have hxp : x ∈ R ∪ family children p :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem hp)
  intro z hz
  rcases (mem_scopeBag z x ss).1 hz with rfl | ⟨s,hs,hxs,hzs⟩
  · exact hxp
  · rcases hc s hs with hr | ⟨q,hq,hf⟩
    · exact False.elim (hxR (hr hxs))
    · have hxq : x ∈ family children q := by
        rcases Finset.mem_union.mp (hf hxs) with hr | ha
        · exact False.elim (hxR hr)
        · exact (Finset.mem_inter.mp ha).1
      rcases Finset.mem_insert.mp hxq with heq | hpar
      · subst q
        rcases Finset.mem_insert.mp (own_family_small hchild hf hzs) with rfl | hr
        · exact hxp
        · exact Finset.mem_union_left _ hr
      · have hqp : q = p := hu x hxR q p hpar hp
        subst q
        rcases Finset.mem_union.mp (hf hzs) with hr | ha
        · exact Finset.mem_union_left _ hr
        · exact Finset.mem_union_right _ (Finset.mem_inter.mp ha).1

theorem bag_without_parent {R A : Finset V} {children : V → Finset V}
    {ss : List (Finset V)} {x : V}
    (hc : Controlled R A children ss) (hxR : x ∉ R)
    (hp : ∀ p, x ∉ children p)
    (hchild : ∀ y ∈ children x, y ∈ A → y ∈ R) :
    scopeBag x ss ⊆ insert x R := by
  intro z hz
  rcases (mem_scopeBag z x ss).1 hz with rfl | ⟨s,hs,hxs,hzs⟩
  · exact Finset.mem_insert_self _ _
  · rcases hc s hs with hr | ⟨q,hq,hf⟩
    · exact False.elim (hxR (hr hxs))
    · have hxq : x ∈ family children q := by
        rcases Finset.mem_union.mp (hf hxs) with hr | ha
        · exact False.elim (hxR hr)
        · exact (Finset.mem_inter.mp ha).1
      rcases Finset.mem_insert.mp hxq with heq | hpar
      · subst q
        exact own_family_small hchild hf hzs
      · exact False.elim (hp q hpar)

/-- Eliminating one nonreticulation preserves the family ownership invariant. -/
theorem controlled_step {R A : Finset V} {children : V → Finset V}
    {ss : List (Finset V)} {x : V}
    (hR : R ⊆ A) (hc : Controlled R A children ss)
    (hx : x ∈ A) (hxR : x ∉ R) (hu : UniqueParents R children)
    (hn : NoLoops children)
    (hparent : ∀ p, x ∈ children p → p ∈ A)
    (hchild : ∀ y ∈ children x, y ∈ A → y ∈ R) :
    Controlled R (A.erase x) children (scopeStep x ss) := by
  intro s hs
  simp only [scopeStep, List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq] at hs
  rcases hs with ⟨hs,hxs⟩ | heq
  · rcases hc s hs with hr | ⟨p,hp,hf⟩
    · exact Or.inl hr
    · by_cases hpx : p = x
      · subst p
        apply Or.inl
        intro z hz
        rcases Finset.mem_insert.mp (own_family_small hchild hf hz) with rfl | hr
        · exact False.elim (hxs hz)
        · exact hr
      · apply Or.inr
        refine ⟨p, Finset.mem_erase.mpr ⟨hpx,hp⟩, ?_⟩
        intro z hz
        rcases Finset.mem_union.mp (hf hz) with hr | ha
        · exact Finset.mem_union_left _ hr
        · rcases Finset.mem_inter.mp ha with ⟨hfam,halive⟩
          have hzx : z ≠ x := by intro h; subst z; exact hxs hz
          exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hfam, Finset.mem_erase.mpr ⟨hzx,halive⟩⟩)
  · subst s
    by_cases hp : ∃ p, x ∈ children p
    · obtain ⟨p,hp⟩ := hp
      have hpx : p ≠ x := by intro h; subst p; exact hn x hp
      apply Or.inr
      refine ⟨p, Finset.mem_erase.mpr ⟨hpx,hparent p hp⟩, ?_⟩
      intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzx,hzb⟩
      have hza := bag_live hR hc hx hzb
      rcases Finset.mem_union.mp (bag_with_parent hc hxR hu hp hchild hzb) with hr | hf
      · exact Finset.mem_union_left _ hr
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hf, Finset.mem_erase.mpr ⟨hzx,hza⟩⟩)
    · apply Or.inl
      intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzx,hzb⟩
      have hnp : ∀ p, x ∉ children p := by simpa only [not_exists] using hp
      rcases Finset.mem_insert.mp (bag_without_parent hc hxR hnp hchild hzb) with h | hr
      · exact False.elim (hzx h)
      · exact hr

theorem bucket_card_bound {R A : Finset V} {children : V → Finset V}
    {ss : List (Finset V)} {x : V} {d : ℕ}
    (hc : Controlled R A children ss) (hxR : x ∉ R)
    (hu : UniqueParents R children)
    (hchild : ∀ y ∈ children x, y ∈ A → y ∈ R)
    (hd : ∀ p, (children p).card ≤ d) :
    (scopeBag x ss).card ≤ R.card + d + 1 := by
  by_cases hp : ∃ p, x ∈ children p
  · obtain ⟨p,hp⟩ := hp
    calc
      (scopeBag x ss).card ≤ (R ∪ family children p).card :=
        Finset.card_le_card (bag_with_parent hc hxR hu hp hchild)
      _ ≤ R.card + (family children p).card := Finset.card_union_le _ _
      _ ≤ R.card + d + 1 := by
        have h := Finset.card_insert_le p (children p)
        have hdeg := hd p
        dsimp [family]
        omega
  · have hnp : ∀ p, x ∉ children p := by simpa only [not_exists] using hp
    have h := Finset.card_le_card (bag_without_parent hc hxR hnp hchild)
    have hi := Finset.card_insert_le x R
    omega

section FiniteSchedule

variable {n : ℕ}

/-- Reticulations are retained throughout; other vertices are removed in
decreasing topological index. -/
def active (R : Finset (Fin n)) (k : ℕ) : Finset (Fin n) :=
  R ∪ Finset.univ.filter (fun v => v.val < k)

theorem mem_active (R : Finset (Fin n)) (k : ℕ) (v : Fin n) :
    v ∈ active R k ↔ v ∈ R ∨ v.val < k := by simp [active]

theorem active_zero (R : Finset (Fin n)) : active R 0 = R := by
  ext v; simp [active]

theorem active_full (R : Finset (Fin n)) : active R n = Finset.univ := by
  ext v; simp [active, v.isLt]

theorem active_skip (R : Finset (Fin n)) (k : ℕ) (hk : k < n)
    (hx : (⟨k,hk⟩ : Fin n) ∈ R) : active R (k+1) = active R k := by
  ext v
  simp only [mem_active]
  constructor
  · rintro (hr | hv)
    · exact Or.inl hr
    · by_cases hlt : v.val < k
      · exact Or.inr hlt
      · have heq : v = (⟨k,hk⟩ : Fin n) := by apply Fin.ext; change v.val = k; omega
        exact Or.inl (heq.symm ▸ hx)
  · rintro (hr | hv)
    · exact Or.inl hr
    · exact Or.inr (by omega)

theorem active_erase (R : Finset (Fin n)) (k : ℕ) (hk : k < n)
    (hx : (⟨k,hk⟩ : Fin n) ∉ R) :
    (active R (k+1)).erase ⟨k,hk⟩ = active R k := by
  ext v
  simp only [Finset.mem_erase, mem_active]
  constructor
  · rintro ⟨hne,hr | hv⟩
    · exact Or.inl hr
    · apply Or.inr
      have hvne : v.val ≠ k := by intro h; exact hne (Fin.ext h)
      omega
  · rintro (hr | hv)
    · refine ⟨?_,Or.inl hr⟩
      intro h; subst v; exact hx hr
    · refine ⟨?_,Or.inr (by omega)⟩
      intro h
      have he := congrArg Fin.val h
      simp only at he
      omega

def runPrefix (R : Finset (Fin n)) : (k : ℕ) → k ≤ n →
    List (Finset (Fin n)) → List (Finset (Fin n))
  | 0, _, ss => ss
  | k+1, hk, ss =>
    let x : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    runPrefix R k (Nat.le_of_lt (Nat.lt_of_succ_le hk)) (if x ∈ R then ss else scopeStep x ss)

def prefixBuckets (R : Finset (Fin n)) : (k : ℕ) → k ≤ n →
    List (Finset (Fin n)) → List ℕ
  | 0, _, _ => []
  | k+1, hk, ss =>
    let x : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    if x ∈ R then prefixBuckets R k (Nat.le_of_lt (Nat.lt_of_succ_le hk)) ss
    else (scopeBag x ss).card :: prefixBuckets R k (Nat.le_of_lt (Nat.lt_of_succ_le hk)) (scopeStep x ss)

theorem prefix_correct (children : Fin n → Finset (Fin n))
    (R : Finset (Fin n)) (d : ℕ)
    (horder : ∀ p q, q ∈ children p → p.val < q.val)
    (hu : UniqueParents R children) (hd : ∀ p, (children p).card ≤ d)
    (k : ℕ) (hk : k ≤ n) (ss : List (Finset (Fin n)))
    (hc : Controlled R (active R k) children ss) :
    Controlled R R children (runPrefix R k hk ss) ∧
      ∀ b ∈ prefixBuckets R k hk ss, b ≤ R.card + d + 1 := by
  induction k generalizing ss with
  | zero => simpa [runPrefix,prefixBuckets,active_zero] using hc
  | succ k ih =>
    have hkn : k < n := by omega
    let x : Fin n := ⟨k,hkn⟩
    by_cases hxR : x ∈ R
    · have he := active_skip R k hkn hxR
      have hc' : Controlled R (active R k) children ss := by simpa only [he] using hc
      simpa [runPrefix,prefixBuckets,x,hxR] using ih (by omega) ss hc'
    · have hx : x ∈ active R (k+1) := (mem_active _ _ _).2 (Or.inr (by simp [x]))
      have hR : R ⊆ active R (k+1) := fun _ h => (mem_active _ _ _).2 (Or.inl h)
      have hn : NoLoops children := by
        intro p hp; exact (Nat.lt_irrefl _) (horder p p hp)
      have hparent : ∀ p, x ∈ children p → p ∈ active R (k+1) := by
        intro p hp
        have hlt := horder p x hp
        apply (mem_active _ _ _).2
        exact Or.inr (by dsimp [x] at hlt; omega)
      have hchild : ∀ y ∈ children x, y ∈ active R (k+1) → y ∈ R := by
        intro y hy hlive
        rcases (mem_active _ _ _).1 hlive with hr | hlt
        · exact hr
        · have hxy := horder x y hy
          dsimp [x] at hxy
          omega
      have hc' := controlled_step hR hc hx hxR hu hn hparent hchild
      have he := active_erase R k hkn hxR
      have hc'' : Controlled R (active R k) children (scopeStep x ss) := by
        simpa only [x, he] using hc'
      obtain ⟨hend,hwidth⟩ := ih (by omega) (scopeStep x ss) hc''
      constructor
      · simpa [runPrefix,x,hxR] using hend
      · intro b hb
        have hb' : b = (scopeBag x ss).card ∨
            b ∈ prefixBuckets R k (by omega) (scopeStep x ss) := by
          simpa [prefixBuckets,x,hxR] using hb
        rcases hb' with rfl | hb'
        · exact bucket_card_bound hc hxR hu hchild hd
        · exact hwidth b hb'

/-- Every concrete family factor can be compiled at its original vertex. -/
theorem initial_controlled (children : Fin n → Finset (Fin n))
    (R : Finset (Fin n)) (ss : List (Finset (Fin n)))
    (hf : ∀ s ∈ ss, ∃ p, s ⊆ family children p) :
    Controlled R (active R n) children ss := by
  rw [active_full]
  intro s hs
  obtain ⟨p,hp⟩ := hf s hs
  apply Or.inr
  refine ⟨p, Finset.mem_univ p, ?_⟩
  intro z hz
  exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp hz,Finset.mem_univ z⟩)

theorem reticulation_schedule_width (children : Fin n → Finset (Fin n))
    (R : Finset (Fin n)) (d : ℕ)
    (horder : ∀ p q, q ∈ children p → p.val < q.val)
    (hu : UniqueParents R children) (hd : ∀ p, (children p).card ≤ d)
    (ss : List (Finset (Fin n)))
    (hf : ∀ s ∈ ss, ∃ p, s ⊆ family children p) :
    (∀ b ∈ prefixBuckets R n (le_refl n) ss, b ≤ R.card + d + 1) ∧
    (∀ s ∈ runPrefix R n (le_refl n) ss, s ⊆ R) := by
  obtain ⟨hc,hw⟩ := prefix_correct children R d horder hu hd n (le_refl n) ss
    (initial_controlled children R ss hf)
  refine ⟨hw,?_⟩
  intro s hs
  exact controlled_live (Finset.Subset.refl R) hc hs

end FiniteSchedule
end ScopeBounds
end ReticulateDP
