import Mathlib


/-!
The exact two-side representation of a single-reticulation blob.  Lists start at
the reticulation end of a side.  A side reversal is a choice of coordinates, not
a paid head move.  No result is asserted here about extracting these coordinates
from an arbitrary graph; that separate boundary is documented in GraphBridge.md.
-/

namespace HeadComponentsChallenge

variable {α β : Type*}

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

namespace Tree

def leaves : Tree α → List α
  | .leaf x => [x]
  | .fork a b => leaves a ++ leaves b

def weight : Tree α → ℕ
  | .leaf _ => 0
  | .fork a b => weight a + weight b + 1

def taxa (t : Tree α) : Multiset α := t.leaves

@[simp] theorem taxa_leaf (x : α) : (leaf x).taxa = {x} := rfl

@[simp] theorem taxa_fork (a b : Tree α) : (fork a b).taxa = a.taxa + b.taxa := by
  simp [taxa, leaves]

theorem leaves_ne_nil (t : Tree α) : t.leaves ≠ [] := by
  induction t with
  | leaf x => simp [leaves]
  | fork a b ha hb => simp [leaves, ha]

theorem weight_zero (t : Tree α) : t.weight = 0 ↔ ∃ x, t = leaf x := by
  cases t <;> simp [weight]

end Tree

def forestTaxa (ts : List (Tree α)) : Multiset α := (ts.map Tree.taxa).sum

def forestWeight (ts : List (Tree α)) : ℕ := (ts.map Tree.weight).sum

@[simp] theorem forestTaxa_nil : forestTaxa ([] : List (Tree α)) = 0 := rfl
@[simp] theorem forestTaxa_cons (t : Tree α) (ts : List (Tree α)) :
    forestTaxa (t :: ts) = t.taxa + forestTaxa ts := by simp [forestTaxa]
@[simp] theorem forestTaxa_append (as bs : List (Tree α)) :
    forestTaxa (as ++ bs) = forestTaxa as + forestTaxa bs := by simp [forestTaxa]

@[simp] theorem forestTaxa_leaf_map (xs : List α) :
    forestTaxa (xs.map Tree.leaf) = (xs : Multiset α) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

@[simp] theorem forestWeight_nil : forestWeight ([] : List (Tree α)) = 0 := rfl
@[simp] theorem forestWeight_cons (t : Tree α) (ts : List (Tree α)) :
    forestWeight (t :: ts) = t.weight + forestWeight ts := by simp [forestWeight]
@[simp] theorem forestWeight_append (as bs : List (Tree α)) :
    forestWeight (as ++ bs) = forestWeight as + forestWeight bs := by simp [forestWeight]

structure Core (α : Type*) where
  left : List (Tree α)
  right : List (Tree α)
  focus : Tree α
  deriving DecidableEq

namespace Core

def Valid (c : Core α) : Prop := c.left ≠ [] ∨ c.right ≠ []

def taxa (c : Core α) : Multiset α :=
  forestTaxa c.left + forestTaxa c.right + c.focus.taxa

def forest (c : Core α) : List (Tree α) := c.focus :: (c.left ++ c.right)

def pack (h : Tree α) (ts : List (Tree α)) : Core α := ⟨ts, [], h⟩

def Packed (ts : List (Tree α)) (c : Core α) : Prop :=
  c.right = [] ∧ c.focus :: c.left = ts

@[simp] theorem pack_valid (h : Tree α) (ts : List (Tree α)) :
    (pack h ts).Valid ↔ ts ≠ [] := by simp [pack, Valid]

theorem packed_taxa {ts : List (Tree α)} {c : Core α} (hc : Packed ts c) :
    c.taxa = forestTaxa ts := by
  rcases c with ⟨l, r, h⟩
  rcases hc with ⟨hr, ht⟩
  dsimp at hr ht
  subst r
  subst ts
  simp [taxa, add_comm]

theorem packed_length {ts : List (Tree α)} {c : Core α}
    (hp : Packed ts c) (hc : c.Valid) : 2 ≤ ts.length := by
  rcases c with ⟨l, r, h⟩
  rcases hp with ⟨hr, ht⟩
  dsimp at hr ht
  subst r
  subst ts
  have hl : l ≠ [] := by simpa [Valid] using hc
  cases l <;> simp_all

theorem packed_exists {ts : List (Tree α)} (ht : 2 ≤ ts.length) :
    ∃ c : Core α, Packed ts c ∧ c.Valid := by
  cases ts with
  | nil => simp at ht
  | cons h ts =>
    refine ⟨pack h ts, ⟨rfl, rfl⟩, ?_⟩
    simp only [pack_valid]
    intro he
    simp [he] at ht

end Core

/-- Positive generators; the equivalence closure also permits inverse merges. -/
inductive Local (α : Type*) : Core α → Core α → Prop where
  | splitLeft (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨a :: l, r, b⟩
  | splitRight (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨l, a :: r, b⟩
  | splitLeftRev (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨b :: l, r, a⟩
  | splitRightRev (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨l, b :: r, a⟩
  | swapLeft (l r : List (Tree α)) (a h : Tree α) :
      Local α ⟨a :: l, r, h⟩ ⟨h :: l, r, a⟩
  | swapRight (l r : List (Tree α)) (a h : Tree α) :
      Local α ⟨l, a :: r, h⟩ ⟨l, h :: r, a⟩

/-- Reflection exchanges the names of the two sides and is the same graph. -/
inductive Step (α : Type*) : Core α → Core α → Prop where
  | local {c d} : Local α c d → Step α c d
  | mirror (l r : List (Tree α)) (h : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Step α ⟨l, r, h⟩ ⟨r, l, h⟩

/-- Finite undirected reachability, with coordinate reflection permitted. -/
inductive Reach {α : Type*} : Core α → Core α → Prop where
  | refl (c) : Reach c c
  | step {c d} : Step α c d → Reach c d
  | symm {c d} : Reach c d → Reach d c
  | trans {c d e} : Reach c d → Reach d e → Reach c e

end HeadComponentsChallenge


namespace HeadComponentsChallenge

variable {α β : Type*}

theorem local_taxa {c d : Core α} (h : Local α c d) : c.taxa = d.taxa := by
  cases h <;> simp [Core.taxa] <;> ac_rfl

theorem step_taxa {c d : Core α} (h : Step α c d) : c.taxa = d.taxa := by
  cases h with
  | local h => exact local_taxa h
  | mirror l r f hv => simp [Core.taxa, add_comm]

theorem reach_taxa {c d : Core α} (h : Reach c d) : c.taxa = d.taxa := by
  induction h with
  | refl c => rfl
  | step h => exact step_taxa h
  | symm h ih => exact ih.symm
  | trans h k ih ik => exact ih.trans ik

theorem local_valid {c d : Core α} (h : Local α c d) : c.Valid ∧ d.Valid := by
  cases h <;> simp_all [Core.Valid]

theorem step_valid {c d : Core α} (h : Step α c d) : c.Valid ∧ d.Valid := by
  cases h with
  | local h => exact local_valid h
  | mirror l r f hv => simpa [Core.Valid, or_comm] using And.intro hv hv

theorem reach_valid_iff {c d : Core α} (h : Reach c d) : c.Valid ↔ d.Valid := by
  induction h with
  | refl c => exact Iff.rfl
  | step h => exact iff_of_true (step_valid h).1 (step_valid h).2
  | symm h ih => exact ih.symm
  | trans h k ih ik => exact ih.trans ik

theorem reach_valid {c d : Core α} (h : Reach c d) (hc : c.Valid) : d.Valid :=
  (reach_valid_iff h).mp hc

private theorem loc {c d : Core α} (h : Local α c d) : Reach c d :=
  .step (.local h)

/-- A two-move transfer. The guard is exactly the no-parallel-arc guard. -/
theorem transfer_left (l r : List (Tree α)) (a h : Tree α)
    (hv : l ≠ [] ∨ r ≠ []) :
    Reach (⟨a :: l, r, h⟩ : Core α) ⟨l, a :: r, h⟩ :=
  .trans (loc (.splitLeft l r a h hv)).symm (loc (.splitRight l r a h hv))

theorem transfer_right (l r : List (Tree α)) (a h : Tree α)
    (hv : l ≠ [] ∨ r ≠ []) :
    Reach (⟨l, a :: r, h⟩ : Core α) ⟨a :: l, r, h⟩ :=
  (transfer_left l r a h hv).symm

/-- Seven paid head moves swap two adjacent side subtrees. -/
theorem swap_top_left (l r : List (Tree α)) (a b h : Tree α) :
    Reach (⟨a :: b :: l, r, h⟩ : Core α) ⟨b :: a :: l, r, h⟩ := by
  apply Reach.trans (loc (.swapLeft (b :: l) r a h))
  apply Reach.trans (transfer_left (b :: l) r h a (Or.inl (by simp)))
  apply Reach.trans (loc (.swapLeft l (h :: r) b a))
  apply Reach.trans (loc (.swapRight (a :: l) r h b))
  exact transfer_right (a :: l) r b h (Or.inl (by simp))

/-- Side permutations are consequences of local head moves, not extra generators. -/
theorem side_perm {l l' : List (Tree α)} (p : l.Perm l') :
    ∀ (r : List (Tree α)) (h : Tree α),
      Reach (⟨l, r, h⟩ : Core α) ⟨l', r, h⟩ := by
  induction p with
  | nil => intro r h; exact .refl _
  | @cons a l l' p ih =>
    intro r h
    by_cases hl : l = []
    · have hl' : l' = [] := List.eq_nil_of_length_eq_zero (by simpa [hl] using p.length_eq.symm)
      subst l
      subst l'
      exact .refl _
    · have hl' : l' ≠ [] := by
        intro he
        have hz : l.length = 0 := by simpa [he] using p.length_eq
        exact hl (List.eq_nil_of_length_eq_zero hz)
      apply Reach.trans (transfer_left l r a h (Or.inl hl))
      apply Reach.trans (ih (a :: r) h)
      exact transfer_right l' r a h (Or.inl hl')
  | swap a b l => intro r h; exact swap_top_left l r b a h
  | trans p q ih ik => intro r h; exact .trans (ih r h) (ik r h)

private theorem move_front (pre : List β) (x : β) (post : List β) :
    (pre ++ x :: post).Perm (x :: (pre ++ post)) := by
  induction pre with
  | nil => exact .refl _
  | cons y pre ih =>
    exact (ih.cons y).trans (List.Perm.swap x y (pre ++ post))

/-- Any reordering of the focus and side subtrees can be carried out locally. -/
theorem packed_perm {fs gs : List (Tree α)} (p : fs.Perm gs) :
    ∀ (c d : Core α), Core.Packed fs c → Core.Packed gs d → c.Valid → d.Valid → Reach c d := by
  induction p with
  | nil =>
    intro c d hc hd vc vd
    have := Core.packed_length hc vc
    simp at this
  | @cons a l l' p ih =>
    intro c d hc hd vc vd
    rcases c with ⟨cl, cr, ch⟩
    rcases d with ⟨dl, dr, dh⟩
    rcases hc with ⟨hcr, hcs⟩
    rcases hd with ⟨hdr, hds⟩
    dsimp at hcr hcs hdr hds
    subst cr
    subst dr
    rcases List.cons.inj hcs with ⟨rfl, rfl⟩
    rcases List.cons.inj hds with ⟨rfl, rfl⟩
    exact side_perm p [] a
  | swap a b l =>
    intro c d hc hd vc vd
    rcases c with ⟨cl, cr, ch⟩
    rcases d with ⟨dl, dr, dh⟩
    rcases hc with ⟨hcr, hcs⟩
    rcases hd with ⟨hdr, hds⟩
    dsimp at hcr hcs hdr hds
    subst cr
    subst dr
    rcases List.cons.inj hcs with ⟨rfl, rfl⟩
    rcases List.cons.inj hds with ⟨rfl, rfl⟩
    exact loc (.swapLeft l [] a b)
  | @trans fs gs hs p q ih ik =>
    intro c d hc hd vc vd
    have hlen : 2 ≤ gs.length := by
      rw [← p.length_eq]
      exact Core.packed_length hc vc
    obtain ⟨m, hm, vm⟩ := Core.packed_exists hlen
    exact .trans (ih c m hc hm vc vm) (ik m d hm hd vm vd)

theorem collect_right (r : List (Tree α)) :
    ∀ (l : List (Tree α)) (h : Tree α), l ≠ [] →
      Reach (⟨l, r, h⟩ : Core α) ⟨r.reverse ++ l, [], h⟩ := by
  induction r with
  | nil => intro l h hl; simpa using Reach.refl (⟨l, [], h⟩ : Core α)
  | cons a r ih =>
    intro l h hl
    apply Reach.trans (transfer_right l r a h (Or.inl hl))
    simpa [List.reverse_cons, List.append_assoc] using ih (a :: l) h (by simp)

/-- Every coordinate core reaches a core with all side trees on one side. -/
theorem gather {c : Core α} (hc : c.Valid) :
    ∃ d : Core α, d.right = [] ∧ d.Valid ∧ Reach c d := by
  rcases c with ⟨l, r, h⟩
  rcases hc with hl | hr
  · refine ⟨⟨r.reverse ++ l, [], h⟩, rfl, ?_, collect_right r l h hl⟩
    simp [Core.Valid, hl]
  · by_cases hl : l = []
    · subst l
      exact ⟨⟨r, [], h⟩, rfl, Or.inl hr,
        .step (.mirror [] r h (Or.inr hr))⟩
    · refine ⟨⟨r.reverse ++ l, [], h⟩, rfl, ?_, collect_right r l h hl⟩
      simp [Core.Valid, hl]

theorem zero_weight_forest (fs : List (Tree α)) (hw : forestWeight fs = 0) :
    ∃ xs : List α, fs = xs.map Tree.leaf := by
  induction fs with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    have ht : t.weight = 0 := by simp only [forestWeight_cons] at hw; omega
    have hts : forestWeight ts = 0 := by simp only [forestWeight_cons] at hw; omega
    obtain ⟨a, rfl⟩ := (Tree.weight_zero t).mp ht
    obtain ⟨xs, hxs⟩ := ih hts
    exact ⟨a :: xs, by simp [hxs]⟩

theorem positive_weight_forest (fs : List (Tree α)) (hw : 0 < forestWeight fs) :
    ∃ pre a b post, fs = pre ++ Tree.fork a b :: post := by
  induction fs with
  | nil => simp at hw
  | cons t ts ih =>
    cases t with
    | leaf x =>
      have hts : 0 < forestWeight ts := by simpa [Tree.weight] using hw
      obtain ⟨pre, a, b, post, he⟩ := ih hts
      exact ⟨Tree.leaf x :: pre, a, b, post, by simp [he]⟩
    | fork a b => exact ⟨[], a, b, ts, rfl⟩

/-- Removing forks terminates and yields the actual multiset of leaf labels. -/
theorem flatten_packed_aux (k : ℕ) :
    ∀ (fs : List (Tree α)) (c : Core α), forestWeight fs = k →
      Core.Packed fs c → c.Valid →
      ∃ (xs : List α) (d : Core α), 2 ≤ xs.length ∧
        Core.Packed (xs.map Tree.leaf) d ∧ d.Valid ∧ Reach c d := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro fs c hw hp hv
    by_cases hk : k = 0
    · obtain ⟨xs, hxs⟩ := zero_weight_forest fs (hw.trans hk)
      refine ⟨xs, c, ?_, hxs ▸ hp, hv, .refl c⟩
      have hlen := Core.packed_length hp hv
      simpa [hxs] using hlen
    · have hpos : 0 < forestWeight fs := by omega
      obtain ⟨pre, a, b, post, hfs⟩ := positive_weight_forest fs hpos
      have hrest : pre ++ post ≠ [] := by
        intro he
        have hz : pre.length + post.length = 0 := by
          have := congrArg List.length he
          simpa using this
        have hlen := Core.packed_length hp hv
        simp only [hfs, List.length_append, List.length_cons] at hlen
        omega
      let c₀ : Core α := ⟨pre ++ post, [], Tree.fork a b⟩
      let c₁ : Core α := ⟨a :: (pre ++ post), [], b⟩
      have v₀ : c₀.Valid := Or.inl hrest
      have v₁ : c₁.Valid := Or.inl (by simp [c₁])
      have h₀ : Reach c c₀ := by
        have p₀ : fs.Perm (Tree.fork a b :: (pre ++ post)) := by
          rw [hfs]
          exact move_front pre (Tree.fork a b) post
        apply packed_perm p₀ c c₀ hp
        · exact ⟨rfl, rfl⟩
        · exact hv
        · exact v₀
      have h₁ : Reach c₀ c₁ := loc (.splitLeft (pre ++ post) [] a b (Or.inl hrest))
      let gs := b :: a :: (pre ++ post)
      have hless : forestWeight gs < k := by
        simp only [hfs, forestWeight_append, forestWeight_cons, Tree.weight] at hw
        dsimp [gs]
        simp only [forestWeight_cons, forestWeight_append]
        omega
      obtain ⟨xs, d, hx, hd, vd, hcd⟩ :=
        ih (forestWeight gs) hless gs c₁ rfl ⟨rfl, rfl⟩ v₁
      exact ⟨xs, d, hx, hd, vd, .trans h₀ (.trans h₁ hcd)⟩

theorem flatten_core {c : Core α} (hc : c.Valid) :
    ∃ (xs : List α) (d : Core α), 2 ≤ xs.length ∧
      Core.Packed (xs.map Tree.leaf) d ∧ d.Valid ∧ Reach c d := by
  obtain ⟨c₀, hr, hv, hcc⟩ := gather hc
  have hp : Core.Packed (c₀.focus :: c₀.left) c₀ := ⟨hr, rfl⟩
  obtain ⟨xs, d, hx, hd, vd, hcd⟩ :=
    flatten_packed_aux (forestWeight (c₀.focus :: c₀.left)) _ c₀ rfl hp hv
  exact ⟨xs, d, hx, hd, vd, .trans hcc hcd⟩

/-- Complete classification, with no bounded-taxon or fixed-shape assumption. -/
theorem core_connected_iff {c d : Core α} (hc : c.Valid) (hd : d.Valid) :
    Reach c d ↔ c.taxa = d.taxa := by
  constructor
  · exact reach_taxa
  · intro he
    obtain ⟨xs, c₀, hx, hpc, vc, hcc⟩ := flatten_core hc
    obtain ⟨ys, d₀, hy, hpd, vd, hdd⟩ := flatten_core hd
    have hxs : c₀.taxa = (xs : Multiset α) := by
      simpa using Core.packed_taxa hpc
    have hys : d₀.taxa = (ys : Multiset α) := by
      simpa using Core.packed_taxa hpd
    have he' : (xs : Multiset α) = (ys : Multiset α) :=
      hxs.symm.trans ((reach_taxa hcc).symm.trans
        (he.trans ((reach_taxa hdd).trans hys)))
    have hp : xs.Perm ys := Multiset.coe_eq_coe.mp he'
    have hmid : Reach c₀ d₀ := packed_perm (hp.map Tree.leaf) c₀ d₀ hpc hpd vc vd
    exact .trans hcc (.trans hmid hdd.symm)

end HeadComponentsChallenge


namespace HeadComponentsChallenge

variable {α β : Type*}

namespace Tree

/-- The ordinary leaf-preserving isomorphism of non-plane rooted binary trees. -/
inductive Iso : Tree α → Tree α → Prop where
  | leaf (x : α) : Iso (.leaf x) (.leaf x)
  | direct {a b c d} : Iso a c → Iso b d → Iso (.fork a b) (.fork c d)
  | cross {a b c d} : Iso a d → Iso b c → Iso (.fork a b) (.fork c d)

theorem iso_refl (t : Tree α) : Iso t t := by
  induction t with
  | leaf x => exact .leaf x
  | fork a b ha hb => exact .direct ha hb

theorem iso_symm {a b : Tree α} (h : Iso a b) : Iso b a := by
  induction h with
  | leaf x => exact .leaf x
  | direct h k ih ik => exact .direct ih ik
  | cross h k ih ik => exact .cross ik ih

theorem iso_trans {a b c : Tree α} (h : Iso a b) (k : Iso b c) : Iso a c := by
  induction h generalizing c with
  | leaf x => cases k; exact .leaf x
  | direct ha hb ia ib =>
    cases k with
    | direct ka kb => exact .direct (ia ka) (ib kb)
    | cross ka kb => exact .cross (ia ka) (ib kb)
  | cross ha hb ia ib =>
    cases k with
    | direct ka kb => exact .cross (ia kb) (ib ka)
    | cross ka kb => exact .direct (ia kb) (ib ka)

theorem iso_taxa {a b : Tree α} (h : Iso a b) : a.taxa = b.taxa := by
  induction h with
  | leaf x => rfl
  | direct h k ih ik => simp [ih, ik]
  | cross h k ih ik => simp [ih, ik, add_comm]

def isoSetoid (α : Type*) : Setoid (Tree α) where
  r := Iso
  iseqv := ⟨iso_refl, iso_symm, iso_trans⟩

end Tree

abbrev UnorderedTree (α : Type*) := Quotient (Tree.isoSetoid α)

def unorderedTaxa (t : UnorderedTree α) : Multiset α :=
  Quotient.lift Tree.taxa (fun _ _ h => Tree.iso_taxa h) t

/-- Each entry is the sibling subtree on the path from cycle top to root.
    The list order is bottom-to-top, while each sibling tree is non-plane. -/
abbrev Exterior (α : Type*) := List (UnorderedTree α)

def exteriorTaxa (e : Exterior α) : Multiset α := (e.map unorderedTaxa).sum

/-- Exact cycle coordinates. No network edges outside the unique cycle move. -/
structure Network (α : Type*) where
  exterior : Exterior α
  core : Core α

namespace Network

def taxa (N : Network α) : Multiset α := exteriorTaxa N.exterior + N.core.taxa

def Good (N : Network α) : Prop := N.core.Valid ∧ N.taxa.Nodup

def signature (N : Network α) : Exterior α × Multiset α :=
  (N.exterior, N.core.taxa)

/-- The local head move generators in the exact single-cycle normal form. -/
def Adj (N M : Network α) : Prop := N.exterior = M.exterior ∧ Step α N.core M.core

inductive Connected : Network α → Network α → Prop where
  | refl (N) : Connected N N
  | step {N M} : Adj N M → Connected N M
  | symm {N M} : Connected N M → Connected M N
  | trans {N M K} : Connected N M → Connected M K → Connected N K

theorem connected_signature {N M : Network α} (h : Connected N M) :
    N.signature = M.signature := by
  induction h with
  | refl N => rfl
  | step h => exact Prod.ext h.1 (step_taxa h.2)
  | symm h ih => exact ih.symm
  | trans h k ih ik => exact ih.trans ik

theorem lift_core (e : Exterior α) {c d : Core α} (h : Reach c d) :
    Connected (⟨e, c⟩ : Network α) ⟨e, d⟩ := by
  induction h with
  | refl c => exact .refl _
  | step h => exact .step ⟨rfl, h⟩
  | symm h ih => exact .symm ih
  | trans h k ih ik => exact .trans ih ik

/-- Complete component classification in the exact one-cycle representation. -/
theorem connected_iff {N M : Network α} (hN : N.Good) (hM : M.Good) :
    Connected N M ↔ N.signature = M.signature := by
  constructor
  · exact connected_signature
  · intro he
    rcases N with ⟨e, c⟩
    rcases M with ⟨f, d⟩
    have hef : e = f := congrArg Prod.fst he
    have hcd : c.taxa = d.taxa := congrArg Prod.snd he
    subst f
    exact lift_core e ((core_connected_iff hN.1 hM.1).mpr hcd)

theorem connected_preserves_taxa {N M : Network α} (h : Connected N M) :
    N.taxa = M.taxa := by
  have hs := connected_signature h
  have he := congrArg Prod.fst hs
  have hc := congrArg Prod.snd hs
  exact congrArg₂ (· + ·) (congrArg exteriorTaxa he) hc

/-- Thus comparison of two finite signatures decides membership in one component. -/
theorem signature_test_correct {N M : Network α} (hN : N.Good) (hM : M.Good) :
    (N.exterior = M.exterior ∧ N.core.taxa = M.core.taxa) ↔ Connected N M := by
  rw [connected_iff hN hM]
  exact Prod.ext_iff.symm

end Network
end HeadComponentsChallenge
