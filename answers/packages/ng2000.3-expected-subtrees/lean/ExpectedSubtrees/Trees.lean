import Init.Data.List.Pairwise
import Init.Data.List.FinRange

namespace ExpectedSubtrees

/-- Finite rooted full binary trees with labels at their leaves. -/
inductive BTree (α : Type) where
  | leaf (label : α)
  | fork (left right : BTree α)
  deriving Repr, DecidableEq

namespace BTree
variable {α : Type}

def Mem (a : α) : BTree α → Prop
  | .leaf b => a = b
  | .fork l r => l.Mem a ∨ r.Mem a

def Unique : BTree α → Prop
  | .leaf _ => True
  | .fork l r => l.Unique ∧ r.Unique ∧ ∀ a, l.Mem a → ¬ r.Mem a

def leafCount : BTree α → Nat
  | .leaf _ => 1
  | .fork l r => l.leafCount + r.leafCount

/-- Some rooted clade contains a,b and excludes c. -/
def Clade (a b c : α) : BTree α → Prop
  | .leaf v => a = v ∧ b = v ∧ c ≠ v
  | .fork l r =>
      ((l.Mem a ∨ r.Mem a) ∧ (l.Mem b ∨ r.Mem b) ∧
        ¬ (l.Mem c ∨ r.Mem c)) ∨ l.Clade a b c ∨ r.Clade a b c

/-- Literal rooted-triple display ab|c, with three distinct present taxa. -/
def Trip (T : BTree α) (a b c : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T.Mem a ∧ T.Mem b ∧ T.Mem c ∧ T.Clade a b c

/-- Rooted binary subtree display, expressed by the rooted triples induced at
each branching of the query. For a query with distinct leaves this is the
usual rooted topological subtree criterion. -/
def Displays (T : BTree α) : BTree α → Prop
  | .leaf a => T.Mem a
  | .fork l r =>
      T.Displays l ∧ T.Displays r ∧
      (∀ a b c, l.Mem a → l.Mem b → r.Mem c → a ≠ b → T.Trip a b c) ∧
      (∀ a b c, r.Mem a → r.Mem b → l.Mem c → a ≠ b → T.Trip a b c)

theorem clade_mem_left (T : BTree α) {a b c : α} (h : T.Clade a b c) : T.Mem a := by
  induction T with
  | leaf v => exact h.1
  | fork l r il ir =>
    rcases h with h | h | h
    · exact h.1
    · exact Or.inl (il h)
    · exact Or.inr (ir h)

theorem root_clade (T : BTree α) {a b c : α}
    (ha : T.Mem a) (hb : T.Mem b) (hc : ¬ T.Mem c) : T.Clade a b c := by
  cases T with
  | leaf v => exact ⟨ha,hb,hc⟩
  | fork l r => exact Or.inl ⟨ha,hb,hc⟩

theorem clade_symm (T : BTree α) {a b c : α} : T.Clade a b c ↔ T.Clade b a c := by
  induction T with
  | leaf v => simp [Clade, and_left_comm]
  | fork l r il ir => simp [Clade, il, ir, and_left_comm]

theorem trip_symm (T : BTree α) {a b c : α} : T.Trip a b c ↔ T.Trip b a c := by
  constructor
  · rintro ⟨hab,hac,hbc,ha,hb,hc,hcl⟩
    exact ⟨Ne.symm hab,hbc,hac,hb,ha,hc,(clade_symm T).1 hcl⟩
  · rintro ⟨hab,hac,hbc,ha,hb,hc,hcl⟩
    exact ⟨Ne.symm hab,hbc,hac,hb,ha,hc,(clade_symm T).1 hcl⟩

theorem displays_cherry (T : BTree α) (a b : α) :
    T.Displays (.fork (.leaf a) (.leaf b)) ↔ T.Mem a ∧ T.Mem b := by
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨ha,hb⟩
    refine ⟨ha,hb,?_,?_⟩ <;> intro x y z hx hy _ hxy
    · exact False.elim (hxy (hx.trans hy.symm))
    · exact False.elim (hxy (hx.trans hy.symm))

theorem displays_triple (T : BTree α) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T.Displays (.fork (.fork (.leaf a) (.leaf b)) (.leaf c)) ↔ T.Trip a b c := by
  simp only [Displays, Mem]
  constructor
  · intro h
    exact h.2.2.1 a b c (Or.inl rfl) (Or.inr rfl) rfl hab
  · intro h
    refine ⟨?_,h.2.2.2.2.2.1,?_,?_⟩
    · exact (displays_cherry T a b).2 ⟨h.2.2.2.1,h.2.2.2.2.1⟩
    · intro x y z hx hy hz hxy
      subst z
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact h
      · exact (trip_symm T).1 h
      · exact False.elim (hxy rfl)
    · intro x y z hx hy _ hxy
      exact False.elim (hxy (hx.trans hy.symm))

theorem clade_mem_right (T : BTree α) {a b c : α} (h : T.Clade a b c) : T.Mem b :=
  clade_mem_left T ((clade_symm T).1 h)

theorem trip_fork_left (l r : BTree α) {a b c : α} (h : l.Trip a b c) :
    (fork l r).Trip a b c := by
  rcases h with ⟨hab,hac,hbc,ha,hb,hc,hcl⟩
  exact ⟨hab,hac,hbc,Or.inl ha,Or.inl hb,Or.inl hc,Or.inr (Or.inl hcl)⟩

theorem trip_fork_right (l r : BTree α) {a b c : α} (h : r.Trip a b c) :
    (fork l r).Trip a b c := by
  rcases h with ⟨hab,hac,hbc,ha,hb,hc,hcl⟩
  exact ⟨hab,hac,hbc,Or.inr ha,Or.inr hb,Or.inr hc,Or.inr (Or.inr hcl)⟩

theorem trip_fork_iff (l r : BTree α) (hu : (fork l r).Unique) (a b c : α) :
    (fork l r).Trip a b c ↔
      l.Trip a b c ∨ r.Trip a b c ∨
      (a ≠ b ∧ l.Mem a ∧ l.Mem b ∧ r.Mem c) ∨
      (a ≠ b ∧ r.Mem a ∧ r.Mem b ∧ l.Mem c) := by
  constructor
  · rintro ⟨hab,hac,hbc,_,_,hc,hcl⟩
    rcases hcl with hroot | hl | hr
    · exact False.elim (hroot.2.2 hc)
    · rcases hc with hc | hc
      · exact Or.inl ⟨hab,hac,hbc,clade_mem_left _ hl,clade_mem_right _ hl,hc,hl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hab,clade_mem_left _ hl,clade_mem_right _ hl,hc⟩))
    · rcases hc with hc | hc
      · exact Or.inr (Or.inr (Or.inr ⟨hab,clade_mem_left _ hr,clade_mem_right _ hr,hc⟩))
      · exact Or.inr (Or.inl ⟨hab,hac,hbc,clade_mem_left _ hr,clade_mem_right _ hr,hc,hr⟩)
  · rintro (hl | hr | hleft | hright)
    · exact trip_fork_left l r hl
    · exact trip_fork_right l r hr
    · rcases hleft with ⟨hab,ha,hb,hc⟩
      have hn : ¬ l.Mem c := fun h => hu.2.2 c h hc
      refine ⟨hab,?_,?_,Or.inl ha,Or.inl hb,Or.inr hc,?_⟩
      · intro h; subst c; exact hn ha
      · intro h; subst c; exact hn hb
      · exact Or.inr (Or.inl (root_clade l ha hb hn))
    · rcases hright with ⟨hab,ha,hb,hc⟩
      have hn : ¬ r.Mem c := hu.2.2 c hc
      refine ⟨hab,?_,?_,Or.inr ha,Or.inr hb,Or.inl hc,?_⟩
      · intro h; subst c; exact hn ha
      · intro h; subst c; exact hn hb
      · exact Or.inr (Or.inr (root_clade r ha hb hn))

/-- The recursive display predicate is exactly leaf inclusion and inclusion
of every displayed rooted triple of the binary query. -/
theorem displays_iff_triples (T S : BTree α) (hu : S.Unique) :
    T.Displays S ↔
      (∀ a, S.Mem a → T.Mem a) ∧
      (∀ a b c, S.Trip a b c → T.Trip a b c) := by
  induction S with
  | leaf v =>
    constructor
    · intro hv
      refine ⟨?_,?_⟩
      · intro a ha; exact ha ▸ hv
      · intro a b c h
        exact False.elim (h.1 (h.2.2.2.1.trans h.2.2.2.2.1.symm))
    · intro h; exact h.1 v rfl
  | fork l r il ir =>
    have hl := il hu.1
    have hr := ir hu.2.1
    constructor
    · rintro ⟨hdl,hdr,hcrossl,hcrossr⟩
      have xl := hl.1 hdl
      have xr := hr.1 hdr
      refine ⟨?_,?_⟩
      · intro a ha
        exact ha.elim (xl.1 a) (xr.1 a)
      · intro a b c h
        rcases (trip_fork_iff l r hu a b c).1 h with h | h | h | h
        · exact xl.2 a b c h
        · exact xr.2 a b c h
        · exact hcrossl a b c h.2.1 h.2.2.1 h.2.2.2 h.1
        · exact hcrossr a b c h.2.1 h.2.2.1 h.2.2.2 h.1
    · rintro ⟨hm,ht⟩
      refine ⟨hl.2 ⟨?_,?_⟩,hr.2 ⟨?_,?_⟩,?_,?_⟩
      · intro a ha; exact hm a (Or.inl ha)
      · intro a b c h; exact ht a b c (trip_fork_left l r h)
      · intro a ha; exact hm a (Or.inr ha)
      · intro a b c h; exact ht a b c (trip_fork_right l r h)
      · intro a b c ha hb hc hab
        exact ht a b c ((trip_fork_iff l r hu a b c).2
          (Or.inr (Or.inr (Or.inl ⟨hab,ha,hb,hc⟩))))
      · intro a b c ha hb hc hab
        exact ht a b c ((trip_fork_iff l r hu a b c).2
          (Or.inr (Or.inr (Or.inr ⟨hab,ha,hb,hc⟩))))

end BTree

/-- One unused anchor and three distinct leaves per Boolean block. -/
abbrev Label (n : Nat) := Option (Fin n × Fin 3)

def lab {n : Nat} (i : Fin n) (p : Fin 3) : Label n := some (i,p)

def trueTree {n : Nat} (i : Fin n) : BTree (Label n) :=
  .fork (.fork (.leaf (lab i 0)) (.leaf (lab i 1))) (.leaf (lab i 2))

def falseTree {n : Nat} (i : Fin n) : BTree (Label n) :=
  .fork (.leaf (lab i 0)) (.fork (.leaf (lab i 1)) (.leaf (lab i 2)))

def block {n : Nat} (bits : Fin n → Bool) (i : Fin n) : BTree (Label n) :=
  if bits i then trueTree i else falseTree i

def pairTree {n : Nat} (i j : Fin n) : BTree (Label n) :=
  .fork (trueTree i) (trueTree j)

def truth {n : Nat} (T : BTree (Label n)) (i : Fin n) : Prop :=
  T.Trip (lab i 0) (lab i 1) (lab i 2)

def Separated {n : Nat} (T : BTree (Label n)) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ p q r : Fin 3, p ≠ q →
    T.Trip (lab i p) (lab i q) (lab j r)

def assemble {n : Nat} (bits : Fin n → Bool) : List (Fin n) → BTree (Label n)
  | [] => .leaf none
  | i :: is => .fork (block bits i) (assemble bits is)

def canonical {n : Nat} (bits : Fin n → Bool) : BTree (Label n) :=
  assemble bits (List.finRange n)

private theorem fin3_cases (p : Fin 3) : p = 0 ∨ p = 1 ∨ p = 2 := by omega

@[simp] theorem mem_trueTree {n : Nat} (i : Fin n) (a : Label n) :
    (trueTree i).Mem a ↔ ∃ p : Fin 3, a = lab i p := by
  simp only [trueTree,BTree.Mem]
  constructor
  · rintro ((rfl | rfl) | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨p,rfl⟩
    rcases fin3_cases p with rfl | rfl | rfl <;> simp

@[simp] theorem mem_falseTree {n : Nat} (i : Fin n) (a : Label n) :
    (falseTree i).Mem a ↔ ∃ p : Fin 3, a = lab i p := by
  simp only [falseTree,BTree.Mem]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨p,rfl⟩
    rcases fin3_cases p with rfl | rfl | rfl <;> simp

@[simp] theorem mem_block {n : Nat} (bits : Fin n → Bool) (i : Fin n) (a : Label n) :
    (block bits i).Mem a ↔ ∃ p : Fin 3, a = lab i p := by
  simp only [block]; split <;> simp

@[simp] theorem mem_assemble {n : Nat} (bits : Fin n → Bool) (is : List (Fin n))
    (i : Fin n) (p : Fin 3) : (assemble bits is).Mem (lab i p) ↔ i ∈ is := by
  induction is with
  | nil => simp [assemble,BTree.Mem,lab]
  | cons j js ih =>
    simp only [assemble,BTree.Mem,mem_block,ih,List.mem_cons]
    simp [lab]

theorem canonical_full {n : Nat} (bits : Fin n → Bool) (a : Label n) :
    (canonical bits).Mem a := by
  cases a with
  | none =>
    unfold canonical
    have aux (is : List (Fin n)) : (assemble bits is).Mem none := by
      induction is with
      | nil => rfl
      | cons i is ih => exact Or.inr ih
    exact aux _
  | some a => exact (mem_assemble bits _ a.1 a.2).2 (List.mem_finRange _)

theorem display_single {n : Nat} (T : BTree (Label n)) (i : Fin n) :
    T.Displays (trueTree i) ↔ truth T i := by
  exact BTree.displays_triple T _ _ _ (by simp [lab]) (by simp [lab]) (by simp [lab])

theorem display_pair {n : Nat} (T : BTree (Label n)) (hsep : Separated T)
    (i j : Fin n) (hij : i ≠ j) :
    T.Displays (pairTree i j) ↔ truth T i ∧ truth T j := by
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  rw [display_single,display_single]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨hi,hj⟩
    refine ⟨hi,hj,?_,?_⟩
    · intro a b c ha hb hc hab
      rcases (mem_trueTree i a).1 ha with ⟨p,rfl⟩
      rcases (mem_trueTree i b).1 hb with ⟨q,rfl⟩
      rcases (mem_trueTree j c).1 hc with ⟨r,rfl⟩
      exact hsep i j hij p q r (fun h => hab (congrArg (lab i) h))
    · intro a b c ha hb hc hab
      rcases (mem_trueTree j a).1 ha with ⟨p,rfl⟩
      rcases (mem_trueTree j b).1 hb with ⟨q,rfl⟩
      rcases (mem_trueTree i c).1 hc with ⟨r,rfl⟩
      exact hsep j i (Ne.symm hij) p q r (fun h => hab (congrArg (lab j) h))

@[simp] theorem mem_block_label {n : Nat} (bits : Fin n → Bool) (i j : Fin n)
    (p : Fin 3) : (block bits i).Mem (lab j p) ↔ j = i := by
  simp [lab]

@[simp] theorem unique_trueTree {n : Nat} (i : Fin n) : (trueTree i).Unique := by
  simp [trueTree,BTree.Unique,BTree.Mem,lab]

@[simp] theorem unique_falseTree {n : Nat} (i : Fin n) : (falseTree i).Unique := by
  simp [falseTree,BTree.Unique,BTree.Mem,lab]

@[simp] theorem unique_block {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    (block bits i).Unique := by
  simp only [block]; split <;> simp

theorem unique_assemble {n : Nat} (bits : Fin n → Bool) (is : List (Fin n))
    (hn : is.Nodup) : (assemble bits is).Unique := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    have hs := List.nodup_cons.mp hn
    refine ⟨unique_block bits i,ih hs.2,?_⟩
    intro a ha hb
    rcases (mem_block bits i a).1 ha with ⟨p,rfl⟩
    exact hs.1 ((mem_assemble bits is i p).1 hb)

theorem canonical_unique {n : Nat} (bits : Fin n → Bool) : (canonical bits).Unique := by
  exact unique_assemble bits _ (List.nodup_finRange n)

theorem unique_pairTree {n : Nat} (i j : Fin n) (hij : i ≠ j) :
    (pairTree i j).Unique := by
  refine ⟨unique_trueTree i,unique_trueTree j,?_⟩
  intro a ha hb
  rcases (mem_trueTree i a).1 ha with ⟨p,rfl⟩
  rcases (mem_trueTree j (lab i p)).1 hb with ⟨q,hq⟩
  exact hij (by simpa [lab] using congrArg (fun a : Label n => a.map Prod.fst) hq)

theorem clade_assemble_same {n : Nat} (bits : Fin n → Bool) (is : List (Fin n))
    (i : Fin n) (p q r : Fin 3) :
    (assemble bits is).Clade (lab i p) (lab i q) (lab i r) ↔
      i ∈ is ∧ (block bits i).Clade (lab i p) (lab i q) (lab i r) := by
  induction is with
  | nil => simp [assemble,BTree.Clade,lab]
  | cons j js ih =>
    change (((block bits j).Mem _ ∨ (assemble bits js).Mem _) ∧
        ((block bits j).Mem _ ∨ (assemble bits js).Mem _) ∧
        ¬ ((block bits j).Mem _ ∨ (assemble bits js).Mem _)) ∨
        (block bits j).Clade _ _ _ ∨ (assemble bits js).Clade _ _ _ ↔ _
    rw [ih]
    simp only [mem_block_label,mem_assemble,List.mem_cons]
    by_cases he : i = j
    · subst j
      simp
    · have hc : ¬ (block bits j).Clade (lab i p) (lab i q) (lab i r) := by
        intro h
        exact he ((mem_block_label bits j i p).1 (BTree.clade_mem_left _ h))
      simp [he,hc]

@[simp] theorem block_true_clade {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    (block bits i).Clade (lab i 0) (lab i 1) (lab i 2) ↔ bits i = true := by
  cases h : bits i <;> simp [block,h,trueTree,falseTree,BTree.Clade,BTree.Mem,lab]

theorem canonical_truth {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    truth (canonical bits) i ↔ bits i = true := by
  simp only [truth,BTree.Trip]
  have hm0 := canonical_full bits (lab i 0)
  have hm1 := canonical_full bits (lab i 1)
  have hm2 := canonical_full bits (lab i 2)
  simp only [hm0,hm1,hm2,true_and]
  rw [canonical,clade_assemble_same]
  simp only [List.mem_finRange,block_true_clade,true_and]
  simp [lab]

theorem clade_assemble_cross {n : Nat} (bits : Fin n → Bool) (is : List (Fin n))
    (i j : Fin n) (hi : i ∈ is) (hij : i ≠ j) (p q r : Fin 3) :
    (assemble bits is).Clade (lab i p) (lab i q) (lab j r) := by
  induction is with
  | nil => simp at hi
  | cons k ks ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst k
      apply Or.inr ∘ Or.inl
      apply BTree.root_clade
      · exact (mem_block_label bits i i p).2 rfl
      · exact (mem_block_label bits i i q).2 rfl
      · exact fun h => hij ((mem_block_label bits i j r).1 h).symm
    · exact Or.inr (Or.inr (ih h))

theorem canonical_separated {n : Nat} (bits : Fin n → Bool) :
    Separated (canonical bits) := by
  intro i j hij p q r hpq
  refine ⟨?_,?_,?_,canonical_full bits _,canonical_full bits _,canonical_full bits _,?_⟩
  · simpa [lab] using hpq
  · simp [lab,hij]
  · simp [lab,hij]
  · exact clade_assemble_cross bits _ i j (List.mem_finRange _) hij p q r

theorem canonical_pair {n : Nat} (bits : Fin n → Bool) (i j : Fin n) (hij : i ≠ j) :
    (canonical bits).Displays (pairTree i j) ↔ bits i = true ∧ bits j = true := by
  rw [display_pair _ (canonical_separated bits) i j hij,canonical_truth,canonical_truth]

@[simp] theorem trueTree_leafCount {n : Nat} (i : Fin n) : (trueTree i).leafCount = 3 := rfl

@[simp] theorem falseTree_leafCount {n : Nat} (i : Fin n) : (falseTree i).leafCount = 3 := rfl

@[simp] theorem block_leafCount {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    (block bits i).leafCount = 3 := by
  simp only [block]; split <;> rfl

@[simp] theorem pairTree_leafCount {n : Nat} (i j : Fin n) : (pairTree i j).leafCount = 6 := rfl

theorem assemble_leafCount {n : Nat} (bits : Fin n → Bool) (is : List (Fin n)) :
    (assemble bits is).leafCount = 3 * is.length + 1 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [assemble,BTree.leafCount,block_leafCount,ih,List.length_cons]; omega

theorem canonical_leafCount {n : Nat} (bits : Fin n → Bool) :
    (canonical bits).leafCount = 3*n+1 := by
  simp [canonical,assemble_leafCount]

theorem clade_assemble_anchor {n : Nat} (bits : Fin n → Bool) (is : List (Fin n))
    (i : Fin n) (hi : i ∈ is) (p q : Fin 3) :
    (assemble bits is).Clade (lab i p) (lab i q) none := by
  induction is with
  | nil => simp at hi
  | cons k ks ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst k
      apply Or.inr ∘ Or.inl
      apply BTree.root_clade
      · exact (mem_block_label bits i i p).2 rfl
      · exact (mem_block_label bits i i q).2 rfl
      · simp [lab]
    · exact Or.inr (Or.inr (ih h))

/-- The unused structural anchor can be made active by a single certainty query. -/
theorem canonical_anchor_trip {n : Nat} (bits : Fin n → Bool) (i : Fin n)
    (p q : Fin 3) (hpq : p ≠ q) :
    (canonical bits).Trip (lab i p) (lab i q) none := by
  refine ⟨?_,?_,?_,canonical_full bits _,canonical_full bits _,canonical_full bits _,?_⟩
  · simpa [lab] using hpq
  · simp [lab]
  · simp [lab]
  · exact clade_assemble_anchor bits _ i (List.mem_finRange _) p q

end ExpectedSubtrees
