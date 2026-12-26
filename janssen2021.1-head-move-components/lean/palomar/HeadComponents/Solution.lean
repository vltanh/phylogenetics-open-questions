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


/-!
Literal directed-edge operations for the hand graph bridge.  The graph is an
actual edge relation on a finite vertex type, not a record containing an assumed
normal-form correspondence.  Fresh subdivision vertices have type `Option V`.
The old reticulation vertex is removed, then the fresh vertex is renamed back.
-/

namespace HeadComponentsChallenge.Literal

variable {V I : Type*}

abbrev Digraph (V : Type*) := V → V → Prop

def deleteArc (E : Digraph V) (a b : V) : Digraph V :=
  fun x y => E x y ∧ ¬ (x = a ∧ y = b)

/-- `none` is a genuinely fresh subdivision vertex. -/
def subdivide (E : Digraph V) (a b : V) : Digraph (Option V)
  | some x, some y => deleteArc E a b x y
  | some x, none => x = a
  | none, some y => y = b
  | none, none => False

def adjacent (E : Digraph V) (x y : V) : Prop := E x y ∨ E y x

def withinTwo (E : Digraph V) (x y : V) : Prop :=
  x = y ∨ adjacent E x y ∨ ∃ z, adjacent E x z ∧ adjacent E z y

@[simp] theorem adjacent_fresh (E : Digraph V) (a b x : V) :
    adjacent (subdivide E a b) (some x) none ↔ x = a ∨ x = b := by
  simp [adjacent, subdivide]

theorem adjacent_old (E : Digraph V) (a b x y : V)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    adjacent (subdivide E a b) (some x) (some y) ↔ adjacent E x y := by
  simp [adjacent, subdivide, deleteArc, hxa, hxb]

/-- Exact radius criterion in a literal subdivided graph; no coordinate model is
    used in its hypotheses. -/
theorem radius_iff (E : Digraph V) (v p h a b : V)
    (hn : ∀ x, adjacent E v x ↔ x = p ∨ x = h) :
    withinTwo (subdivide E a b) (some v) none ↔
      v = a ∨ v = b ∨ p = a ∨ p = b ∨ h = a ∨ h = b := by
  by_cases hva : v = a
  · exact iff_of_true (Or.inr (Or.inl ((adjacent_fresh E a b v).mpr (Or.inl hva))))
      (Or.inl hva)
  by_cases hvb : v = b
  · exact iff_of_true (Or.inr (Or.inl ((adjacent_fresh E a b v).mpr (Or.inr hvb))))
      (Or.inr (Or.inl hvb))
  constructor
  · rintro (he | he | ⟨z, hvz, hzn⟩)
    · cases he
    · exact False.elim (((adjacent_fresh E a b v).mp he).elim hva hvb)
    · cases z with
      | none => exact False.elim (((adjacent_fresh E a b v).mp hvz).elim hva hvb)
      | some x =>
        have hx := (hn x).mp ((adjacent_old E a b v x hva hvb).mp hvz)
        have ht := (adjacent_fresh E a b x).mp hzn
        rcases hx with rfl | rfl <;> rcases ht with ht | ht <;> simp_all
  · intro he
    simp only [hva, hvb, false_or] at he
    rcases he with he | he | he | he
    · refine Or.inr (Or.inr ⟨some p, ?_, ?_⟩)
      · exact (adjacent_old E a b v p hva hvb).mpr ((hn p).mpr (Or.inl rfl))
      · exact (adjacent_fresh E a b p).mpr (Or.inl he)
    · refine Or.inr (Or.inr ⟨some p, ?_, ?_⟩)
      · exact (adjacent_old E a b v p hva hvb).mpr ((hn p).mpr (Or.inl rfl))
      · exact (adjacent_fresh E a b p).mpr (Or.inr he)
    · refine Or.inr (Or.inr ⟨some h, ?_, ?_⟩)
      · exact (adjacent_old E a b v h hva hvb).mpr ((hn h).mpr (Or.inr rfl))
      · exact (adjacent_fresh E a b h).mpr (Or.inl he)
    · refine Or.inr (Or.inr ⟨some h, ?_, ?_⟩)
      · exact (adjacent_old E a b v h hva hvb).mpr ((hn h).mpr (Or.inr rfl))
      · exact (adjacent_fresh E a b h).mpr (Or.inr he)

theorem deleted_neighbors (E : Digraph V) (u v p h : V)
    (huv : u ≠ v) (hpu : p ≠ u)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    ∀ x, adjacent (deleteArc E u v) v x ↔ x = p ∨ x = h := by
  intro x
  simp only [adjacent, deleteArc, hin, hout]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, hxu⟩)
    · exact Or.inr hx
    · rcases hx with hx | hx
      · exact False.elim (hxu ⟨hx, rfl⟩)
      · exact Or.inl hx
  · rintro (rfl | hx)
    · exact Or.inr ⟨Or.inr rfl, fun he => hpu he.1⟩
    · exact Or.inl ⟨hx, fun he => huv he.1.symm⟩

/-- Definition 7's local-radius condition forces the target arc to meet the old
    head, its other parent, or its child.  The reticulation degrees imply this. -/
theorem head_target_exhaustion (E : Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpu : p ≠ u)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    withinTwo (subdivide (deleteArc E u v) a b) (some v) none ↔
      v = a ∨ v = b ∨ p = a ∨ p = b ∨ h = a ∨ h = b :=
  radius_iff _ v p h a b (deleted_neighbors E u v p h huv hpu hin hout)

/-- Removing a degree-(1,1) vertex, including the vertex itself. -/
def suppress (E : Digraph V) (v p h : V) : Digraph V :=
  fun x y => x ≠ v ∧ y ≠ v ∧ (E x y ∨ (x = p ∧ y = h))

/-- The literal delete, subdivide, suppress, reattach sequence, with fresh head. -/
def finished (E : Digraph V) (u v p h a b : V) : Digraph (Option V) :=
  fun x y => suppress (subdivide (deleteArc E u v) a b) (some v) (some p) (some h) x y ∨
    (x = some u ∧ y = none)

def reuse [DecidableEq V] (v x : V) : Option V := if x = v then none else some x

/-- The usual three-arc head rewiring, keeping the old name for the fresh head. -/
def headRewire (E : Digraph V) (u v p h a b : V) : Digraph V :=
  fun x y => deleteArc (deleteArc (deleteArc (deleteArc E u v) p v) v h) a b x y ∨
    (x = p ∧ y = h) ∨ (x = u ∧ y = v) ∨
    (x = a ∧ y = v) ∨ (x = v ∧ y = b)

theorem reuse_injective [DecidableEq V] (v : V) : Function.Injective (reuse v) := by
  intro x y he
  by_cases hx : x = v <;> by_cases hy : y = v <;> simp_all [reuse]

theorem reuse_avoids_old [DecidableEq V] (v x : V) : reuse v x ≠ some v := by
  by_cases hx : x = v <;> simp [reuse, hx]

/-- Reuse covers exactly the vertices remaining after the old head is removed. -/
theorem reuse_range [DecidableEq V] (v : V) (z : Option V) :
    (∃ x, reuse v x = z) ↔ z ≠ some v := by
  constructor
  · rintro ⟨x, rfl⟩
    exact reuse_avoids_old v x
  · intro hz
    cases z with
    | none => exact ⟨v, by simp [reuse]⟩
    | some x =>
      have hx : x ≠ v := fun he => hz (congrArg some he)
      exact ⟨x, by simp [reuse, hx]⟩

/-- This is an identity of actual edge relations, proved from the local degrees;
    it is not a definition asserting that coordinates represent head moves. -/
theorem literal_rewire_eq [DecidableEq V] (E : Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpv : p ≠ v) (hhv : h ≠ v) (hav : a ≠ v) (hbv : b ≠ v)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    (fun x y => finished E u v p h a b (reuse v x) (reuse v y)) =
      headRewire E u v p h a b := by
  funext x y
  apply propext
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst x; subst y
    simp [finished, suppress, subdivide, deleteArc, reuse, headRewire,
      hin, hout, huv, hpv, hhv, hav, hbv, Ne.symm huv, Ne.symm hpv,
      Ne.symm hhv, Ne.symm hav, Ne.symm hbv] <;> tauto
  · subst x
    simp [finished, suppress, subdivide, deleteArc, reuse, headRewire,
      hy, hout, huv, hpv, hhv, hav, hbv, Ne.symm huv, Ne.symm hpv,
      Ne.symm hhv, Ne.symm hav, Ne.symm hbv] <;> tauto
  · subst y
    simp [finished, suppress, subdivide, deleteArc, reuse, headRewire,
      hx, hin, huv, hpv, hhv, hav, hbv, Ne.symm huv, Ne.symm hpv,
      Ne.symm hhv, Ne.symm hav, Ne.symm hbv] <;> tauto
  · simp [finished, suppress, subdivide, deleteArc, reuse, headRewire, hx, hy]

/-- Every edge whose source lies outside the edited source set is unchanged. -/
theorem exterior_unchanged (E : Digraph V) (u v p h a b x y : V)
    (hxu : x ≠ u) (hxp : x ≠ p) (hxv : x ≠ v) (hxa : x ≠ a) :
    headRewire E u v p h a b x y ↔ E x y := by
  simp [headRewire, deleteArc, hxu, hxp, hxv, hxa]

/-- Cardinalities of the actual finite incoming and outgoing neighbor sets. -/
noncomputable def inDegree (E : Digraph V) (x : V) : ℕ := Nat.card {y // E y x}
noncomputable def outDegree (E : Digraph V) (x : V) : ℕ := Nat.card {y // E x y}

theorem outDegree_transport (E F : Digraph V) (x : V) (e : V ≃ V)
    (he : ∀ y, F x y ↔ E x (e y)) : outDegree F x = outDegree E x :=
  Nat.card_congr (e.subtypeEquiv he)

theorem inDegree_transport (E F : Digraph V) (x : V) (e : V ≃ V)
    (he : ∀ y, F y x ↔ E (e y) x) : inDegree F x = inDegree E x :=
  Nat.card_congr (e.subtypeEquiv he)

/-- An increasing natural-number ranking is a concrete acyclicity witness. -/
def Ranked (E : Digraph V) : Prop := ∃ r : V → ℕ, ∀ x y, E x y → r x < r y

/-- The ranking excludes every nonempty directed closed walk. -/
theorem ranked_no_cycle (E : Digraph V) (hr : Ranked E) (x : V) :
    ¬ Relation.TransGen E x x := by
  obtain ⟨r, hr⟩ := hr
  have path_lt : ∀ {a b}, Relation.TransGen E a b → r a < r b := by
    intro a b hab
    induction hab with
    | single he => exact hr _ _ he
    | tail _ he ih => exact lt_trans ih (hr _ _ he)
  intro hx
  exact (Nat.lt_irrefl (r x)) (path_lt hx)

/-- Literal rooted graph data; our network statements use finite vertex types. -/
structure Rooted (V A : Type*) where
  edge : Digraph V
  root : V
  taxon : V → Option A

namespace Rooted

variable {A : Type*}

def withEdges (G : Rooted V A) (E : Digraph V) : Rooted V A :=
  ⟨E, G.root, G.taxon⟩

/-- Binary degrees and distinct leaf labels, with exactly the designated
    reticulation. No component or move correspondence is included here. -/
def Shape (G : Rooted V A) (v : V) : Prop :=
  G.root ≠ v ∧ G.taxon G.root = none ∧ G.taxon v = none ∧
  inDegree G.edge G.root = 0 ∧ outDegree G.edge G.root = 1 ∧
  inDegree G.edge v = 2 ∧ outDegree G.edge v = 1 ∧
  (∀ x, x ≠ G.root → x ≠ v → inDegree G.edge x = 1 ∧
    ((G.taxon x = none ∧ outDegree G.edge x = 2) ∨
      (G.taxon x ≠ none ∧ outDegree G.edge x = 0))) ∧
  (∀ x y a, G.taxon x = some a → G.taxon y = some a → x = y)

def IsTierOne (G : Rooted V A) (v : V) : Prop := Ranked G.edge ∧ G.Shape v

/-- The intrinsic ranking and binary degrees imply that every vertex is
    reached from the designated root; reachability is not an assumed field. -/
theorem root_reaches (G : Rooted V A) (v : V) (hG : G.IsTierOne v) (x : V) :
    Relation.ReflTransGen G.edge G.root x := by
  obtain ⟨⟨r, hr⟩, hs⟩ := hG
  rcases hs with ⟨hrv, hlabelRoot, hlabelV, hinRoot, houtRoot, hinV, houtV, hrest, hlabels⟩
  have predecessor : ∀ y, y ≠ G.root → ∃ z, G.edge z y := by
    intro y hy
    have hpos : 0 < inDegree G.edge y := by
      by_cases hyv : y = v
      · simpa [hyv, hinV]
      · rw [(hrest y hy hyv).1]
        decide
    have hcard : 0 < Nat.card {z // G.edge z y} := hpos
    obtain ⟨⟨z, hz⟩⟩ := (Nat.card_pos_iff.mp hcard).1
    exact ⟨z, hz⟩
  have reaches : ∀ n, ∀ y, r y = n → Relation.ReflTransGen G.edge G.root y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hy
      by_cases hyr : y = G.root
      · subst y
        exact .refl
      · obtain ⟨z, hz⟩ := predecessor y hyr
        have hlt : r z < n := by simpa [hy] using hr z y hz
        exact (ih (r z) hlt z rfl).tail hz
  exact reaches (r x) x rfl

theorem shape_withEdges (G : Rooted V A) (F : Digraph V) (v : V)
    (hd : ∀ x, inDegree F x = inDegree G.edge x ∧ outDegree F x = outDegree G.edge x) :
    (G.withEdges F).Shape v ↔ G.Shape v := by
  have hi : ∀ x, inDegree F x = inDegree G.edge x := fun x => (hd x).1
  have ho : ∀ x, outDegree F x = outDegree G.edge x := fun x => (hd x).2
  simp [Shape, withEdges, hi, ho]

/-- A literal nontrivial distance-1 head operation between valid tier-one graphs.
    The output is defined by the fresh-vertex procedure, not by coordinate rules. -/
def HeadMove [DecidableEq V] (G H : Rooted V A) : Prop :=
  G.root = H.root ∧ G.taxon = H.taxon ∧
  ∃ u v p h a b,
    G.IsTierOne v ∧ H.IsTierOne v ∧ u ≠ p ∧ u ≠ v ∧ p ≠ v ∧ h ≠ v ∧
    a ≠ v ∧ b ≠ v ∧ deleteArc G.edge u v a b ∧
    (∀ x, G.edge x v ↔ x = u ∨ x = p) ∧
    (∀ y, G.edge v y ↔ y = h) ∧
    H.edge = (fun x y => finished G.edge u v p h a b (reuse v x) (reuse v y)) ∧
    withinTwo (subdivide (deleteArc G.edge u v) a b) (some v) none

end Rooted

/-- Concrete port vertices. `outside` can contain any finite remaining graph. -/
inductive Port (I : Type*) where
  | outside : I → Port I
  | u | p | v | h | a | b
  deriving DecidableEq, Fintype

namespace Port

variable (K : Digraph (Port I))

/-- The background contains neither of the two internal patch vertices. -/
def splitContext : Digraph (Port I) :=
  fun x y => K x y ∧ x ≠ v ∧ x ≠ h ∧ y ≠ v ∧ y ≠ h

def splitBefore : Digraph (Port I) := fun x y =>
  splitContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = v ∧ y = h) ∨ (x = h ∧ y = a) ∨ (x = h ∧ y = b)

def splitAfter : Digraph (Port I) := fun x y =>
  splitContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = h) ∨
    (x = h ∧ y = v) ∨ (x = h ∧ y = a) ∨ (x = v ∧ y = b)

/-- The side/focus interchange has no background edges out of p or at v. -/
def swapContext : Digraph (Port I) :=
  fun x y => K x y ∧ x ≠ p ∧ x ≠ v ∧ y ≠ v

def swapBefore : Digraph (Port I) := fun x y =>
  swapContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = p ∧ y = a) ∨ (x = v ∧ y = h)

def swapAfter : Digraph (Port I) := fun x y =>
  swapContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = p ∧ y = h) ∨ (x = v ∧ y = a)

/-- The split patch is extracted from four ordinary raw neighbor equations.
    No hypothesis equates the graph with a coordinate realization. -/
theorem split_extract (E : Digraph (Port I))
    (hinv : ∀ x, E x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, E v y ↔ y = h)
    (hinh : ∀ x, E x h ↔ x = v)
    (houth : ∀ y, E h y ↔ y = a ∨ y = b) :
    E = splitBefore E := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [splitBefore, splitContext, hinv, houtv, hinh, houth]

/-- The swap patch is likewise extracted from the raw local neighborhoods. -/
theorem swap_extract (E : Digraph (Port I))
    (hinv : ∀ x, E x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, E v y ↔ y = h)
    (houtp : ∀ y, E p y ↔ y = v ∨ y = a) :
    E = swapBefore E := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [swapBefore, swapContext, hinv, houtv, houtp]

/-- A focus split is exactly one literal head rewiring in arbitrary background. -/
theorem split_rewire :
    headRewire (splitBefore K) u v p h h b = splitAfter K := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [headRewire, deleteArc, splitBefore, splitAfter, splitContext]

/-- Interchanging the adjacent pendant and focus is exactly one head rewiring. -/
theorem swap_rewire :
    headRewire (swapBefore K) u v p h p a = swapAfter K := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [headRewire, deleteArc, swapBefore, swapAfter, swapContext]

theorem split_literal [DecidableEq I] :
    (fun x y => finished (splitBefore K) u v p h h b (reuse v x) (reuse v y)) =
      splitAfter K := by
  rw [literal_rewire_eq]
  · exact split_rewire K
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro x; cases x <;> simp [splitBefore, splitContext]
  · intro y; cases y <;> simp [splitBefore, splitContext]

theorem swap_literal [DecidableEq I] :
    (fun x y => finished (swapBefore K) u v p h p a (reuse v x) (reuse v y)) =
      swapAfter K := by
  rw [literal_rewire_eq]
  · exact swap_rewire K
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro x; cases x <;> simp [swapBefore, swapContext]
  · intro y; cases y <;> simp [swapBefore, swapContext]

theorem split_radius :
    withinTwo (subdivide (deleteArc (splitBefore K) u v) h b) (some v) none := by
  refine Or.inr (Or.inr ⟨some h, ?_, ?_⟩)
  · simp [adjacent, subdivide, deleteArc, splitBefore, splitContext]
  · simp

theorem swap_radius :
    withinTwo (subdivide (deleteArc (swapBefore K) u v) p a) (some v) none := by
  refine Or.inr (Or.inr ⟨some p, ?_, ?_⟩)
  · simp [adjacent, subdivide, deleteArc, swapBefore, swapContext]
  · simp

theorem split_ranked [DecidableEq I] (hr : Ranked (splitBefore K)) :
    Ranked (splitAfter K) := by
  obtain ⟨r, hr⟩ := hr
  have huv := hr u v (by simp [splitBefore])
  have hpv := hr p v (by simp [splitBefore])
  have hvh := hr v h (by simp [splitBefore])
  have hha := hr h a (by simp [splitBefore])
  have hhb := hr h b (by simp [splitBefore])
  let s := Equiv.swap (v : Port I) h
  refine ⟨fun x => r (s x), ?_⟩
  intro x y he
  rcases he with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hx : s x = x := Equiv.swap_apply_of_ne_of_ne he.2.1 he.2.2.1
    have hy : s y = y := Equiv.swap_apply_of_ne_of_ne he.2.2.2.1 he.2.2.2.2
    simpa [hx, hy] using hr x y (Or.inl he)
  · simpa [s, Equiv.swap_apply_def] using lt_trans huv hvh
  · simpa [s, Equiv.swap_apply_def] using hpv
  · simpa [s, Equiv.swap_apply_def] using hvh
  · simpa [s, Equiv.swap_apply_def] using lt_trans hvh hha
  · simpa [s, Equiv.swap_apply_def] using hhb

/-- The swap is acyclic under the natural pendant-frontier ranking condition.
    The condition is explicit; general DAG extraction is not silently assumed. -/
theorem swap_ranked (r : Port I → ℕ)
    (hr : ∀ x y, swapBefore K x y → r x < r y) (hva : r v < r a) :
    Ranked (swapAfter K) := by
  refine ⟨r, ?_⟩
  intro x y he
  rcases he with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hr x y (Or.inl he)
  · exact hr u v (by simp [swapBefore])
  · exact hr p v (by simp [swapBefore])
  · exact lt_trans (hr p v (by simp [swapBefore])) (hr v h (by simp [swapBefore]))
  · exact hva

def splitOutPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | p => Equiv.swap v h
  | v => Equiv.swap h b
  | h => Equiv.swap v b
  | _ => Equiv.refl _

def splitInPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | v => Equiv.swap p h
  | h => Equiv.swap v p
  | b => Equiv.swap h v
  | _ => Equiv.refl _

def swapOutPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | p => Equiv.swap a h
  | v => Equiv.swap a h
  | _ => Equiv.refl _

def swapInPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | a => Equiv.swap p v
  | h => Equiv.swap p v
  | _ => Equiv.refl _

theorem split_out_transport [DecidableEq I] (x y : Port I) :
    splitAfter K x y ↔ splitBefore K x (splitOutPerm x y) := by
  cases x <;> cases y <;>
    simp [splitAfter, splitBefore, splitContext, splitOutPerm, Equiv.swap_apply_def]

theorem split_in_transport [DecidableEq I] (x y : Port I) :
    splitAfter K y x ↔ splitBefore K (splitInPerm x y) x := by
  cases x <;> cases y <;>
    simp [splitAfter, splitBefore, splitContext, splitInPerm, Equiv.swap_apply_def]

theorem swap_out_transport [DecidableEq I] (x y : Port I) :
    swapAfter K x y ↔ swapBefore K x (swapOutPerm x y) := by
  cases x <;> cases y <;>
    simp [swapAfter, swapBefore, swapContext, swapOutPerm, Equiv.swap_apply_def]

theorem swap_in_transport [DecidableEq I] (x y : Port I) :
    swapAfter K y x ↔ swapBefore K (swapInPerm x y) x := by
  cases x <;> cases y <;>
    simp [swapAfter, swapBefore, swapContext, swapInPerm, Equiv.swap_apply_def]

/-- The realization preserves every vertex's incoming and outgoing degrees. -/
theorem split_degrees [DecidableEq I] (x : Port I) :
    inDegree (splitAfter K) x = inDegree (splitBefore K) x ∧
      outDegree (splitAfter K) x = outDegree (splitBefore K) x :=
  ⟨inDegree_transport _ _ x (splitInPerm x) (split_in_transport K x),
    outDegree_transport _ _ x (splitOutPerm x) (split_out_transport K x)⟩

theorem swap_degrees [DecidableEq I] (x : Port I) :
    inDegree (swapAfter K) x = inDegree (swapBefore K) x ∧
      outDegree (swapAfter K) x = outDegree (swapBefore K) x :=
  ⟨inDegree_transport _ _ x (swapInPerm x) (swap_in_transport K x),
    outDegree_transport _ _ x (swapOutPerm x) (swap_out_transport K x)⟩

theorem split_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) (hxh : x ≠ h) :
    splitAfter K x y ↔ splitBefore K x y := by
  cases x <;> cases y <;> simp_all [splitAfter, splitBefore, splitContext]

theorem swap_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) :
    swapAfter K x y ↔ swapBefore K x y := by
  cases x <;> cases y <;> simp_all [swapAfter, swapBefore, swapContext]

/-- A split realizes a legal literal distance-1 head move of actual finite
    binary rooted graphs, preserving the fixed root and every leaf label. -/
theorem split_headMove {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hE : G.edge = splitBefore K) (hG : G.IsTierOne v) :
    Rooted.HeadMove G (G.withEdges (splitAfter K)) := by
  have hd : ∀ x, inDegree (splitAfter K) x = inDegree G.edge x ∧
      outDegree (splitAfter K) x = outDegree G.edge x := by
    simpa [hE] using split_degrees K
  have hH : (G.withEdges (splitAfter K)).IsTierOne v := by
    refine ⟨split_ranked K ?_, (Rooted.shape_withEdges G _ v hd).mpr hG.2⟩
    simpa [hE] using hG.1
  refine ⟨rfl, rfl, u, v, p, h, h, b, hG, hH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [hE, deleteArc, splitBefore, splitContext]
  · intro x; cases x <;> simp [hE, splitBefore, splitContext]
  · intro y; cases y <;> simp [hE, splitBefore, splitContext]
  · simpa [Rooted.withEdges, hE] using (split_literal K).symm
  · simpa [hE] using split_radius K

/-- The adjacent-side swap realizes a legal move under an explicit increasing
    ranking that places both pendant roots below the reticulation. -/
theorem swap_headMove {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hE : G.edge = swapBefore K) (hG : G.IsTierOne v)
    (r : Port I → ℕ) (hr : ∀ x y, G.edge x y → r x < r y) (hva : r v < r a) :
    Rooted.HeadMove G (G.withEdges (swapAfter K)) := by
  have hd : ∀ x, inDegree (swapAfter K) x = inDegree G.edge x ∧
      outDegree (swapAfter K) x = outDegree G.edge x := by
    simpa [hE] using swap_degrees K
  have hH : (G.withEdges (swapAfter K)).IsTierOne v := by
    refine ⟨swap_ranked K r ?_ hva, (Rooted.shape_withEdges G _ v hd).mpr hG.2⟩
    simpa [hE] using hr
  refine ⟨rfl, rfl, u, v, p, h, p, a, hG, hH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [hE, deleteArc, swapBefore, swapContext]
  · intro x; cases x <;> simp [hE, swapBefore, swapContext]
  · intro y; cases y <;> simp [hE, swapBefore, swapContext]
  · simpa [Rooted.withEdges, hE] using (swap_literal K).symm
  · simpa [hE] using swap_radius K

/-- Raw-graph split soundness with neighborhood hypotheses, rather than an
    assumed normal-form/graph correspondence. -/
theorem split_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (hinh : ∀ x, G.edge x h ↔ x = v)
    (houth : ∀ y, G.edge h y ↔ y = a ∨ y = b) :
    Rooted.HeadMove G (G.withEdges (splitAfter G.edge)) :=
  split_headMove G.edge G (split_extract G.edge hinv houtv hinh houth) hG

/-- Raw-graph swap soundness with the explicit pendant-frontier ranking. -/
theorem swap_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (houtp : ∀ y, G.edge p y ↔ y = v ∨ y = a)
    (r : Port I → ℕ) (hr : ∀ x y, G.edge x y → r x < r y) (hva : r v < r a) :
    Rooted.HeadMove G (G.withEdges (swapAfter G.edge)) :=
  swap_headMove G.edge G (swap_extract G.edge hinv houtv houtp) hG r hr hva


end Port
end HeadComponentsChallenge.Literal
