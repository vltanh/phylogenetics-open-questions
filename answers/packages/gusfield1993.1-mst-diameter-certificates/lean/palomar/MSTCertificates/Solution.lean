import Mathlib

-- BEGIN REPLAY Defs.lean
open scoped BigOperators

/-! Shared definitions. A graft joins two disjoint copies of finite trees by an
edge between their roots. Labels may repeat; vertices are tree occurrences.
Thus zero-cost edges and repeated observed sequences are permitted. -/
namespace MSTCertificatesReplay

structure DistanceLaw {α : Type*} (d : α → α → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

inductive Tree (α : Type*) where
  | tip : α → Tree α
  | graft : Tree α → Tree α → Tree α

@[reducible] def Tree.root {α : Type*} : Tree α → α
  | .tip a => a
  | .graft t _ => t.root

def Tree.nodes {α : Type*} [DecidableEq α] : Tree α → Finset α
  | .tip a => {a}
  | .graft t u => t.nodes ∪ u.nodes

def Tree.cost {α : Type*} (d : α → α → ℝ) : Tree α → ℝ
  | .tip _ => 0
  | .graft t u => t.cost d + u.cost d + d t.root u.root

def Tree.star {α : Type*} (a : α) : List α → Tree α
  | [] => .tip a
  | b :: bs => .graft (Tree.star a bs) (.tip b)

def Tree.map {α β : Type*} (f : α → β) : Tree α → Tree β
  | .tip a => .tip (f a)
  | .graft t u => .graft (t.map f) (u.map f)

inductive Route {α : Type*} : α → α → Type _ where
  | nil (a : α) : Route a a
  | step {a b c : α} : Route b c → Route a c

def Route.edge {α : Type*} (a b : α) : Route a b := .step (.nil b)

def Route.append {α : Type*} {a b c : α} (p : Route a b) (q : Route b c) : Route a c :=
  match p with
  | .nil _ => q
  | .step p' => .step (p'.append q)

def Route.reverse {α : Type*} {a b : α} (p : Route a b) : Route b a :=
  match p with
  | .nil a => .nil a
  | @Route.step _ a b c q => q.reverse.append (Route.edge b a)

def Route.nodes {α : Type*} [DecidableEq α] {a b : α} : Route a b → Finset α
  | .nil a => {a}
  | @Route.step _ a _ _ p => insert a p.nodes

def Route.cost {α : Type*} (d : α → α → ℝ) {a b : α} : Route a b → ℝ
  | .nil _ => 0
  | @Route.step _ a b _ p => d a b + p.cost d

def Route.asTree {α : Type*} {a b : α} : Route a b → Tree α
  | .nil a => .tip a
  | @Route.step _ a _ _ p => .graft (.tip a) p.asTree

/-- Terminal-only labelled trees have the same minimum as the usual metric MST:
identifying equal labels and deleting cycle edges converts one to a usual
spanning tree without increasing cost. -/
def IsMST {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (M : ℝ) : Prop :=
  (∃ t : Tree α, t.nodes = S ∧ t.cost d = M) ∧
    ∀ t : Tree α, t.nodes = S → M ≤ t.cost d

def IsDiameter {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (D : ℝ) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, d a b ≤ D) ∧ ∃ a ∈ S, ∃ b ∈ S, d a b = D

def IsSteinerOptimum {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (W : ℝ) : Prop :=
  (∃ t : Tree α, S ⊆ t.nodes ∧ t.cost d = W) ∧
    ∀ t : Tree α, S ⊆ t.nodes → W ≤ t.cost d

noncomputable def certificate (M D : ℝ) : ℝ := (M + D) / 2

noncomputable def ratioCertificate (M D : ℝ) : ℝ := 2 * M / (M + D)

/-- A certified lower bound on terminal-covering walks with prescribed endpoints.
Such walks can be shortcut to Hamiltonian paths in a pseudometric. -/
def PathLowerBound {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (a b : α) (H : ℝ) : Prop :=
  ∀ p : Route a b, p.nodes = S → H ≤ p.cost d

abbrev StarLeaf (m : ℕ) := Fin m ⊕ Bool
abbrev StarPoint (m : ℕ) := Option (StarLeaf m)

def radius (m : ℕ) (a b : ℝ) : StarPoint m → ℝ
  | none => 0
  | some (.inl _) => a
  | some (.inr _) => b

def starDistance (m : ℕ) (a b : ℝ) (x y : StarPoint m) : ℝ :=
  if x = y then 0 else radius m a b x + radius m a b y

def starTerminals (m : ℕ) : Finset (StarPoint m) := Finset.univ.image some

def anchor (m : ℕ) (hm : 0 < m) : StarPoint m := some (.inl ⟨0, hm⟩)

def starCharge (m : ℕ) (hm : 0 < m) (a b : ℝ) (x : StarPoint m) : ℝ :=
  if x = anchor m hm then 0 else
    match x with
    | none => 0
    | some _ => radius m a b x + a

def cutStep {α : Type*} (c : α → Bool) (x y : α) : ℕ :=
  if c x = c y then 0 else 1

def Route.crossings {α : Type*} (c : α → Bool) {a b : α} : Route a b → ℕ
  | .nil _ => 0
  | @Route.step _ a b _ p => cutStep c a b + p.crossings c

def cutMetric {α ι : Type*} [Fintype ι] (c : ι → α → Bool) (w : ι → ℝ)
    (x y : α) : ℝ := ∑ i, w i * (cutStep (c i) x y : ℝ)

def residual {α ι : Type*} [Fintype ι] (d : α → α → ℝ)
    (c : ι → α → Bool) (w : ι → ℝ) (x y : α) : ℝ := d x y - cutMetric c w x y

structure AdmissibleCuts {α ι : Type*} [DecidableEq α] [Fintype ι]
    (d : α → α → ℝ) (S : Finset α) (c : ι → α → Bool) (w : ι → ℝ) : Prop where
  nonnegative : ∀ i, 0 ≤ w i
  splits : ∀ i, ∃ x ∈ S, ∃ y ∈ S, c i x ≠ c i y
  dominated : ∀ x ∈ S, ∀ y ∈ S, cutMetric c w x y ≤ d x y

noncomputable def splitCertificate {α ι : Type*} [Fintype ι] (d : α → α → ℝ)
    (c : ι → α → Bool) (w : ι → ℝ) (N : ℝ) (a b : α) : ℝ :=
  (N + 2 * (∑ i, w i) - cutMetric c w a b + d a b) / 2

end MSTCertificatesReplay
-- END REPLAY Defs.lean

-- BEGIN REPLAY EditDefs.lean
namespace MSTCertificatesReplay

/-- Literal insertion/deletion scripts. A substitution can be performed as one
deletion and one insertion, so its cost is two in this model. -/
inductive EditWalk {α : Type*} : List α → List α → ℕ → Prop where
  | refl (s : List α) : EditWalk s s 0
  | erase (u : List α) (a : α) (v : List α) : EditWalk (u ++ a :: v) (u ++ v) 1
  | insert (u : List α) (a : α) (v : List α) : EditWalk (u ++ v) (u ++ a :: v) 1
  | trans {s t u : List α} {m n : ℕ} :
      EditWalk s t m → EditWalk t u n → EditWalk s u (m + n)

theorem EditWalk.reverse {α : Type*} {s t : List α} {n : ℕ}
    (h : EditWalk s t n) : EditWalk t s n := by
  induction h with
  | refl s => exact EditWalk.refl s
  | erase u a v => exact EditWalk.insert u a v
  | insert u a v => exact EditWalk.erase u a v
  | trans _ _ ih₁ ih₂ => simpa [Nat.add_comm] using EditWalk.trans ih₂ ih₁

theorem EditWalk.to_empty {α : Type*} (s : List α) : EditWalk s [] s.length := by
  induction s with
  | nil => exact EditWalk.refl []
  | cons a s ih =>
      have h : EditWalk (a :: s) s 1 := by simpa using EditWalk.erase [] a s
      simpa [List.length_cons, Nat.add_comm] using EditWalk.trans h ih

theorem edit_connected {α : Type*} (s t : List α) : ∃ n, EditWalk s t n :=
  ⟨s.length + t.length, EditWalk.trans (EditWalk.to_empty s) (EditWalk.to_empty t).reverse⟩

noncomputable def editNatDistance {α : Type*} (s t : List α) : ℕ := by
  classical
  exact Nat.find (edit_connected s t)

noncomputable def editDistance {α : Type*} (s t : List α) : ℝ := editNatDistance s t

def signedCount {α : Type*} [DecidableEq α] (a : α) (s : List α) : ℤ :=
  (s.map (fun b => if b = a then (1 : ℤ) else -1)).sum

def leafLength (m : ℕ) (a b : ℕ) : StarLeaf m → ℕ
  | .inl _ => a
  | .inr _ => b

def homopolymerWord (m : ℕ) (a b : ℕ) : StarPoint m → List (StarLeaf m)
  | none => []
  | some x => List.replicate (leafLength m a b x) x

end MSTCertificatesReplay
-- END REPLAY EditDefs.lean

-- BEGIN REPLAY Routes.lean
namespace MSTCertificatesReplay

variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

@[simp] theorem Tree.root_mem (t : Tree α) : t.root ∈ t.nodes := by
  induction t with
  | tip a => simp [Tree.root, Tree.nodes]
  | graft t u ih _ => exact Finset.mem_union_left _ ih

theorem Tree.cost_nonneg (hd : DistanceLaw d) (t : Tree α) : 0 ≤ t.cost d := by
  induction t with
  | tip a => simp [Tree.cost]
  | graft t u ih₁ ih₂ =>
      exact add_nonneg (add_nonneg ih₁ ih₂) (hd.nonneg _ _)

@[simp] theorem Route.start_mem {a b : α} (p : Route a b) : a ∈ p.nodes := by
  cases p <;> simp [Route.nodes]

@[simp] theorem Route.end_mem {a b : α} (p : Route a b) : b ∈ p.nodes := by
  induction p with
  | nil a => simp [Route.nodes]
  | step p ih => exact Finset.mem_insert_of_mem ih

@[simp] theorem Route.append_cost {a b c : α} (p : Route a b) (q : Route b c) :
    (p.append q).cost d = p.cost d + q.cost d := by
  induction p with
  | nil a => simp [Route.append, Route.cost]
  | step p ih => simp [Route.append, Route.cost, ih, add_assoc]

@[simp] theorem Route.append_nodes {a b c : α} (p : Route a b) (q : Route b c) :
    (p.append q).nodes = p.nodes ∪ q.nodes := by
  induction p with
  | nil a => simp [Route.append, Route.nodes]
  | step p ih =>
      ext x
      simp [Route.append, Route.nodes, ih, or_assoc]

@[simp] theorem Route.edge_cost (a b : α) : (Route.edge a b).cost d = d a b := by
  simp [Route.edge, Route.cost]

@[simp] theorem Route.edge_nodes (a b : α) : (Route.edge a b).nodes = {a, b} := by
  rfl

@[simp] theorem Route.reverse_cost (hd : DistanceLaw d) {a b : α} (p : Route a b) :
    p.reverse.cost d = p.cost d := by
  induction p with
  | nil a => rfl
  | @step a b c p ih =>
      simp [Route.reverse, Route.cost, ih, hd.symm b a, add_comm]

@[simp] theorem Route.reverse_nodes {a b : α} (p : Route a b) :
    p.reverse.nodes = p.nodes := by
  induction p with
  | nil a => rfl
  | @step a b c p ih =>
      have hb := p.start_mem
      ext x
      simp only [Route.reverse, Route.append_nodes, ih, Route.edge_nodes,
        Route.nodes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inr h
        · subst x; exact Or.inr hb
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h

@[simp] theorem Route.asTree_root {a b : α} (p : Route a b) : p.asTree.root = a := by
  cases p <;> rfl

@[simp] theorem Route.asTree_nodes {a b : α} (p : Route a b) : p.asTree.nodes = p.nodes := by
  induction p with
  | nil a => rfl
  | step p ih =>
      simp [Route.asTree, Tree.nodes, Route.nodes, ih]

@[simp] theorem Route.asTree_cost {a b : α} (p : Route a b) :
    p.asTree.cost d = p.cost d := by
  induction p with
  | nil a => rfl
  | step p ih =>
      simp [Route.asTree, Tree.cost, Tree.root, Route.cost, ih, add_comm]

/-- Insert a genuine closed walk at a vertex encountered by another walk. -/
theorem Route.insert_loop {a b v : α} (p : Route a b) (hv : v ∈ p.nodes)
    (q : Route v v) : ∃ r : Route a b,
      r.nodes = p.nodes ∪ q.nodes ∧ r.cost d = p.cost d + q.cost d := by
  revert hv q
  induction p with
  | nil a =>
      intro hv q
      have he : v = a := by simpa [Route.nodes] using hv
      subst v
      exact ⟨q, by simp [Route.nodes], by simp [Route.cost]⟩
  | @step a b c p ih =>
      intro hv q
      rcases Finset.mem_insert.mp hv with he | hv'
      · subst v
        refine ⟨q.append (Route.step p), ?_, ?_⟩
        · rw [Route.append_nodes, Finset.union_comm]
        · rw [Route.append_cost, add_comm]
      · rcases ih hv' q with ⟨r, hn, hc⟩
        refine ⟨Route.step r, ?_, ?_⟩
        · ext z
          simp [Route.nodes, hn, or_assoc]
        · simp [Route.cost, hc, add_assoc]

/-- Shortcut all nonterminal vertices. This proof constructs the new walk and
uses the triangle inequality at each removed vertex. -/
theorem Route.shortcut_aux (hd : DistanceLaw d) {x y : α} (p : Route x y)
    (S : Finset α) (hy : y ∈ S) :
    ∀ a : α, a ∈ S → ∃ q : Route a y,
      q.nodes = insert a (p.nodes ∩ S) ∧ q.cost d ≤ d a x + p.cost d := by
  induction p with
  | nil x =>
      intro a ha
      refine ⟨Route.edge a x, ?_, ?_⟩
      · ext z
        simp [Route.nodes, hy]
      · simp [Route.cost]
  | @step x z y p ih =>
      intro a ha
      by_cases hx : x ∈ S
      · rcases ih hy x hx with ⟨q, hn, hc⟩
        refine ⟨(Route.edge a x).append q, ?_, ?_⟩
        · ext v
          simp only [Route.append_nodes, Route.edge_nodes, hn, Route.nodes,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter]
          aesop
        · simpa [Route.cost, add_assoc] using add_le_add_right hc (d a x)
      · rcases ih hy a ha with ⟨q, hn, hc⟩
        refine ⟨q, ?_, ?_⟩
        · ext v
          simp only [hn, Route.nodes, Finset.mem_insert, Finset.mem_inter]
          aesop
        · have ht := hd.triangle a x z
          simp only [Route.cost]
          linarith

theorem Route.shortcut (hd : DistanceLaw d) {a b : α} (p : Route a b)
    (S : Finset α) (ha : a ∈ S) (hb : b ∈ S) (hS : S ⊆ p.nodes) :
    ∃ q : Route a b, q.nodes = S ∧ q.cost d ≤ p.cost d := by
  rcases p.shortcut_aux hd S hb a ha with ⟨q, hn, hc⟩
  refine ⟨q, ?_, ?_⟩
  · simpa [Finset.inter_eq_right.mpr hS, Finset.insert_eq_of_mem ha] using hn
  · simpa [hd.self] using hc

end MSTCertificatesReplay
-- END REPLAY Routes.lean

-- BEGIN REPLAY Traversal.lean
namespace MSTCertificatesReplay

variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Construct a closed traversal, rather than assuming a traversal certificate. -/
theorem Tree.closed_walk (hd : DistanceLaw d) (t : Tree α) :
    ∃ p : Route t.root t.root, t.nodes ⊆ p.nodes ∧ p.cost d = 2 * t.cost d := by
  induction t with
  | tip a =>
      exact ⟨Route.nil a, by simp [Tree.nodes, Route.nodes], by simp [Route.cost, Tree.cost]⟩
  | graft t u ih₁ ih₂ =>
      rcases ih₁ with ⟨p, hp, hc⟩
      rcases ih₂ with ⟨q, hq, he⟩
      let r := ((p.append (Route.edge t.root u.root)).append q).append
        (Route.edge u.root t.root)
      refine ⟨r, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · simp only [r, Route.append_nodes, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (hp hx)))
        · simp only [r, Route.append_nodes, Finset.mem_union]
          exact Or.inl (Or.inr (hq hx))
      · simp only [r, Route.append_cost, Route.edge_cost, hc, he, Tree.cost]
        rw [hd.symm u.root t.root]
        ring

theorem Tree.excursion (hd : DistanceLaw d) (t : Tree α) (a : α) :
    ∃ p : Route a a, t.nodes ⊆ p.nodes ∧
      p.cost d = 2 * (t.cost d + d a t.root) := by
  rcases t.closed_walk hd with ⟨q, hq, hc⟩
  let p := ((Route.edge a t.root).append q).append (Route.edge t.root a)
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    simp only [p, Route.append_nodes, Finset.mem_union]
    exact Or.inl (Or.inr (hq hx))
  · simp only [p, Route.append_cost, Route.edge_cost, hc]
    rw [hd.symm t.root a]
    ring

theorem Tree.open_from_root (hd : DistanceLaw d) (t : Tree α) :
    ∀ z ∈ t.nodes, ∃ p : Route t.root z, t.nodes ⊆ p.nodes ∧
      p.cost d ≤ 2 * t.cost d - d t.root z := by
  induction t with
  | tip a =>
      intro z hz
      have he : z = a := by simpa [Tree.nodes] using hz
      subst z
      exact ⟨Route.nil a, by simp [Tree.nodes, Route.nodes], by simp [Tree.cost, Route.cost, hd.self, Tree.root]⟩
  | graft t u ih₁ ih₂ =>
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · rcases ih₁ z hz with ⟨p, hp, hc⟩
        rcases u.excursion hd t.root with ⟨q, hq, he⟩
        refine ⟨q.append p, ?_, ?_⟩
        · intro x hx
          rw [Route.append_nodes]
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_right _ (hp hx)
          · exact Finset.mem_union_left _ (hq hx)
        · simp only [Route.append_cost, he, Tree.cost, Tree.root]
          linarith
      · rcases ih₂ z hz with ⟨q, hq, he⟩
        rcases t.closed_walk hd with ⟨p, hp, hc⟩
        let r := (p.append (Route.edge t.root u.root)).append q
        refine ⟨r, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · simp only [r, Route.append_nodes, Finset.mem_union]
            exact Or.inl (Or.inl (hp hx))
          · simp only [r, Route.append_nodes, Finset.mem_union]
            exact Or.inr (hq hx)
        · have ht := hd.triangle t.root u.root z
          simp only [r, Route.append_cost, Route.edge_cost, hc, Tree.cost, Tree.root]
          linarith

theorem Tree.cross_walk (hd : DistanceLaw d) (t u : Tree α)
    (a b : α) (ha : a ∈ t.nodes) (hb : b ∈ u.nodes) :
    ∃ p : Route a b, t.nodes ∪ u.nodes ⊆ p.nodes ∧
      p.cost d ≤ 2 * (t.cost d + u.cost d + d t.root u.root) - d a b := by
  rcases t.open_from_root hd a ha with ⟨p, hp, hc⟩
  rcases u.open_from_root hd b hb with ⟨q, hq, he⟩
  let r := (p.reverse.append (Route.edge t.root u.root)).append q
  refine ⟨r, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [r, Route.append_nodes, Route.reverse_nodes, Finset.mem_union]
      exact Or.inl (Or.inl (hp hx))
    · simp only [r, Route.append_nodes, Finset.mem_union]
      exact Or.inr (hq hx)
  · have ht₁ := hd.triangle a t.root b
    have ht₂ := hd.triangle t.root u.root b
    rw [hd.symm a t.root] at ht₁
    simp only [r, Route.append_cost, Route.reverse_cost hd, Route.edge_cost]
    linarith

/-- Paper Theorem 1: a covering walk between any two vertices of an arbitrary
labelled finite tree. Repeated labels and zero-cost edges are allowed. -/
theorem Tree.open_walk (hd : DistanceLaw d) (t : Tree α) :
    ∀ a ∈ t.nodes, ∀ b ∈ t.nodes, ∃ p : Route a b,
      t.nodes ⊆ p.nodes ∧ p.cost d ≤ 2 * t.cost d - d a b := by
  induction t with
  | tip x =>
      intro a ha b hb
      have ha' : a = x := by simpa [Tree.nodes] using ha
      have hb' : b = x := by simpa [Tree.nodes] using hb
      subst a; subst b
      exact ⟨Route.nil x, by simp [Tree.nodes, Route.nodes], by simp [Tree.cost, Route.cost, hd.self]⟩
  | graft t u ih₁ ih₂ =>
      intro a ha b hb
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp hb with hb | hb
        · rcases ih₁ a ha b hb with ⟨p, hp, hc⟩
          rcases u.excursion hd t.root with ⟨q, hq, he⟩
          rcases p.insert_loop (hp t.root_mem) q with ⟨r, hn, hr⟩
          refine ⟨r, ?_, ?_⟩
          · intro x hx
            rw [hn]
            rcases Finset.mem_union.mp hx with hx | hx
            · exact Finset.mem_union_left _ (hp hx)
            · exact Finset.mem_union_right _ (hq hx)
          · rw [hr, he]
            simp only [Tree.cost]
            linarith
        · simpa only [Tree.nodes, Tree.cost] using t.cross_walk hd u a b ha hb
      · rcases Finset.mem_union.mp hb with hb | hb
        · rcases u.cross_walk hd t a b ha hb with ⟨p, hp, hc⟩
          refine ⟨p, ?_, ?_⟩
          · simpa only [Tree.nodes, Finset.union_comm] using hp
          · simpa only [Tree.cost, hd.symm u.root t.root, add_comm (u.cost d) (t.cost d)] using hc
        · rcases ih₂ a ha b hb with ⟨p, hp, hc⟩
          rcases t.excursion hd u.root with ⟨q, hq, he⟩
          rcases p.insert_loop (hp u.root_mem) q with ⟨r, hn, hr⟩
          refine ⟨r, ?_, ?_⟩
          · intro x hx
            rw [hn]
            rcases Finset.mem_union.mp hx with hx | hx
            · exact Finset.mem_union_right _ (hq hx)
            · exact Finset.mem_union_left _ (hp hx)
          · rw [hr, he, hd.symm u.root t.root]
            simp only [Tree.cost]
            linarith

end MSTCertificatesReplay
-- END REPLAY Traversal.lean

-- BEGIN REPLAY Certificates.lean
open scoped BigOperators

namespace MSTCertificatesReplay

variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

theorem mst_nonnegative (hd : DistanceLaw d) {S : Finset α} {M : ℝ}
    (hM : IsMST d S M) : 0 ≤ M := by
  rcases hM.1 with ⟨t, _, ht⟩
  rw [← ht]
  exact t.cost_nonneg hd

theorem diameter_nonnegative (hd : DistanceLaw d) {S : Finset α} {D : ℝ}
    (hD : IsDiameter d S D) : 0 ≤ D := by
  rcases hD.2 with ⟨a, _, b, _, he⟩
  rw [← he]
  exact hd.nonneg a b

/-- An explicit finite star; no graph algorithm or existence theorem is assumed. -/
theorem finite_star (a : α) (S : Finset α) : ∃ t : Tree α,
    t.root = a ∧ t.nodes = insert a S ∧ t.cost d = ∑ b ∈ S, d a b := by
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨Tree.tip a, rfl, by simp [Tree.nodes], by simp [Tree.cost]⟩
  | @insert b S hb ih =>
      rcases ih with ⟨t, hr, hn, hc⟩
      refine ⟨Tree.graft t (Tree.tip b), hr, ?_, ?_⟩
      · ext x
        simp [Tree.nodes, hn, or_assoc, or_left_comm, or_comm]
      · simp [Tree.cost, Tree.root, hr, hc, hb, add_comm]

theorem mst_star_upper (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D) :
    M ≤ ((S.card : ℝ) - 1) * D := by
  rcases hD.2 with ⟨a, ha, b, hb, hab⟩
  rcases finite_star (d := d) a (S.erase a) with ⟨t, _, hn, hc⟩
  have hn' : t.nodes = S := by simpa [Finset.insert_erase ha] using hn
  have h₁ := hM.2 t hn'
  rw [hc] at h₁
  have h₂ : (∑ x ∈ S.erase a, d a x) ≤ ∑ _x ∈ S.erase a, D := by
    apply Finset.sum_le_sum
    intro x hx
    exact hD.1 a ha x (Finset.mem_of_mem_erase hx)
  have hcard : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
  have hcast : ((S.erase a).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcard
  have h₃ : (∑ _x ∈ S.erase a, D) = ((S.card : ℝ) - 1) * D := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    congr 1
    linarith
  linarith

/-- Paper Theorem 2(a): a terminal MST plus any terminal separation is bounded
by twice the cost of every evolutionary tree. -/
theorem mst_endpoint_bound (hd : DistanceLaw d) {S : Finset α} {M : ℝ}
    (hM : IsMST d S M) (t : Tree α) (hS : S ⊆ t.nodes)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) :
    M + d a b ≤ 2 * t.cost d := by
  rcases t.open_walk hd a (hS ha) b (hS hb) with ⟨p, hp, hc⟩
  rcases p.shortcut hd S ha hb (Finset.Subset.trans hS hp) with ⟨q, hn, he⟩
  have hm := hM.2 q.asTree (by simpa using hn)
  rw [Route.asTree_cost] at hm
  linarith

/-- Paper Theorem 2(b): the computable diameter certificate. -/
theorem mst_diameter_bound (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (t : Tree α) (hS : S ⊆ t.nodes) : certificate M D ≤ t.cost d := by
  rcases hD.2 with ⟨a, ha, b, hb, he⟩
  have h := mst_endpoint_bound hd hM t hS a b ha hb
  rw [he] at h
  unfold certificate
  linarith

theorem optimum_diameter_bound (hd : DistanceLaw d) {S : Finset α} {M D W : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (hW : IsSteinerOptimum d S W) : certificate M D ≤ W := by
  rcases hW.1 with ⟨t, ht, he⟩
  simpa [he] using mst_diameter_bound hd hM hD t ht

/-- Paper Corollary 3(a): a ratio is reported only when its denominator is positive. -/
theorem certified_ratio (hd : DistanceLaw d) {S : Finset α} {M D W : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (hW : IsSteinerOptimum d S W) (hpos : 0 < M + D) :
    0 < W ∧ M / W ≤ ratioCertificate M D := by
  have hm := mst_nonnegative hd hM
  have hb := optimum_diameter_bound hd hM hD hW
  have hw : 0 < W := by unfold certificate at hb; linarith
  refine ⟨hw, ?_⟩
  unfold ratioCertificate
  apply (div_le_div_iff₀ hw hpos).2
  unfold certificate at hb
  nlinarith

/-- Paper Corollary 3(b): the new ratio never exceeds Gusfield's a priori ratio. -/
theorem ratio_improves_prior (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (hk : 2 ≤ S.card) (hpos : 0 < M + D) :
    ratioCertificate M D ≤ 2 * ((S.card : ℝ) - 1) / (S.card : ℝ) := by
  have hs := mst_star_upper hd hM hD
  have hk' : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  unfold ratioCertificate
  apply (div_le_div_iff₀ hpos hk').2
  nlinarith

/-- Paper Corollary 3(c): the improvement is strict precisely away from equality
in the elementary MST-versus-diameter inequality. -/
theorem ratio_strict_iff {k M D : ℝ} (hk : 0 < k) (hpos : 0 < M + D) :
    ratioCertificate M D < 2 * (k - 1) / k ↔ M < (k - 1) * D := by
  unfold ratioCertificate
  rw [div_lt_div_iff₀ hpos hk]
  constructor <;> intro h <;> nlinarith

/-- Paper Corollary 3(d): when M=D, the given terminal MST is itself optimal. -/
theorem mst_is_optimal_of_diameter (hd : DistanceLaw d) {S : Finset α} {M : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S M) : IsSteinerOptimum d S M := by
  constructor
  · rcases hM.1 with ⟨t, ht, hc⟩
    exact ⟨t, by simpa [ht], hc⟩
  · intro t ht
    have h := mst_diameter_bound hd hM hD t ht
    unfold certificate at h
    linarith

/-- Paper Theorem 4: endpoint-aware path lower bounds yield stronger tree
certificates. The covering walk is constructed from the actual tree. -/
theorem endpoint_path_certificate (hd : DistanceLaw d) {S : Finset α}
    {a b : α} {H : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hH : PathLowerBound d S a b H) (t : Tree α) (ht : S ⊆ t.nodes) :
    (H + d a b) / 2 ≤ t.cost d := by
  rcases t.open_walk hd a (ht ha) b (ht hb) with ⟨p, hp, hc⟩
  rcases p.shortcut hd S ha hb (Finset.Subset.trans ht hp) with ⟨q, hq, he⟩
  have hh := hH q hq
  linarith

end MSTCertificatesReplay
-- END REPLAY Certificates.lean

-- BEGIN REPLAY Stars.lean
open scoped BigOperators

namespace MSTCertificatesReplay

variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- A vertex-charge lower bound for terminal-only trees. The anchor is arbitrary,
not necessarily the structural root, so this covers every spanning-tree topology. -/
theorem Tree.cover_charge (hd : DistanceLaw d) (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (t : Tree α) :
    (∀ x ∈ t.nodes, ∀ y ∈ t.nodes, x ≠ y → w y ≤ d x y) →
    ∀ r ∈ t.nodes, (∑ x ∈ t.nodes, w x) ≤ t.cost d + w r := by
  induction t with
  | tip a =>
      intro _ r hr
      have he : r = a := by simpa [Tree.nodes] using hr
      subst r
      simp [Tree.nodes, Tree.cost]
  | graft t u ih₁ ih₂ =>
      intro hcharge r hr
      have ht : ∀ x ∈ t.nodes, ∀ y ∈ t.nodes, x ≠ y → w y ≤ d x y := by
        intro x hx y hy hne
        exact hcharge x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy) hne
      have hu : ∀ x ∈ u.nodes, ∀ y ∈ u.nodes, x ≠ y → w y ≤ d x y := by
        intro x hx y hy hne
        exact hcharge x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) hne
      have hi : 0 ≤ ∑ x ∈ t.nodes ∩ u.nodes, w x :=
        Finset.sum_nonneg (fun x _ => hw x)
      have hs : (∑ x ∈ t.nodes ∪ u.nodes, w x) + (∑ x ∈ t.nodes ∩ u.nodes, w x) =
          (∑ x ∈ t.nodes, w x) + (∑ x ∈ u.nodes, w x) := Finset.sum_union_inter
      have hy : w u.root ≤ d t.root u.root + ∑ x ∈ t.nodes ∩ u.nodes, w x := by
        by_cases he : t.root = u.root
        · have hm : u.root ∈ t.nodes ∩ u.nodes := by
            exact Finset.mem_inter.mpr ⟨he ▸ t.root_mem, u.root_mem⟩
          have hle : w u.root ≤ ∑ x ∈ t.nodes ∩ u.nodes, w x :=
            Finset.single_le_sum (fun x _ => hw x) hm
          rw [he, hd.self]
          simpa using hle
        · have hle := hcharge t.root (Finset.mem_union_left _ t.root_mem)
            u.root (Finset.mem_union_right _ u.root_mem) he
          linarith
      have hx : w t.root ≤ d t.root u.root + ∑ x ∈ t.nodes ∩ u.nodes, w x := by
        by_cases he : t.root = u.root
        · simpa [he] using hy
        · have hle := hcharge u.root (Finset.mem_union_right _ u.root_mem)
            t.root (Finset.mem_union_left _ t.root_mem) (Ne.symm he)
          rw [hd.symm u.root t.root] at hle
          linarith
      rcases Finset.mem_union.mp hr with hr | hr
      · have h₁ := ih₁ ht r hr
        have h₂ := ih₂ hu u.root u.root_mem
        simp only [Tree.nodes, Tree.cost]
        linarith
      · have h₁ := ih₁ ht t.root t.root_mem
        have h₂ := ih₂ hu r hr
        simp only [Tree.nodes, Tree.cost]
        linarith

theorem star_distance_law (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    DistanceLaw (starDistance m a b) := by
  have hr : ∀ x : StarPoint m, 0 ≤ radius m a b x := by
    intro x
    rcases x with _ | (i | q) <;> simp [radius, ha, hb]
  constructor
  · intro x y
    unfold starDistance
    split_ifs
    · exact le_refl 0
    · exact add_nonneg (hr x) (hr y)
  · intro x
    simp [starDistance]
  · intro x y
    simp only [starDistance, eq_comm]
    split_ifs <;> ring
  · intro x y z
    by_cases hxy : x = y
    · subst y; simp [starDistance]
    by_cases hyz : y = z
    · subst z; simp [starDistance]
    by_cases hxz : x = z
    · subst z
      simp [starDistance, hxy, Ne.symm hxy]
      linarith [hr x, hr y]
    · simp only [starDistance, if_neg hxy, if_neg hyz, if_neg hxz]
      linarith [hr y]

@[simp] theorem mem_starTerminals (m : ℕ) (x : StarPoint m) :
    x ∈ starTerminals m ↔ x ≠ none := by
  cases x <;> simp [starTerminals]

@[simp] theorem anchor_mem (m : ℕ) (hm : 0 < m) : anchor m hm ∈ starTerminals m := by
  simp [anchor]

theorem star_terminal_sum (m : ℕ) (f : StarPoint m → ℝ) :
    (∑ x ∈ starTerminals m, f x) = ∑ y : StarLeaf m, f (some y) := by
  unfold starTerminals
  exact Finset.sum_image (Option.some_injective _).injOn

theorem radius_sum (m : ℕ) (a b : ℝ) :
    (∑ x ∈ starTerminals m, radius m a b x) = (m : ℝ) * a + 2 * b := by
  rw [star_terminal_sum, Fintype.sum_sum_type]
  simp [radius, two_mul]

theorem star_terminals_card (m : ℕ) : (starTerminals m).card = m + 2 := by
  rw [starTerminals, Finset.card_image_of_injective _ (Option.some_injective _)]
  simp [Fintype.card_sum, StarLeaf]

theorem star_charge_sum (m : ℕ) (hm : 0 < m) (a b : ℝ) :
    (∑ x ∈ starTerminals m, starCharge m hm a b x) = 2 * (m : ℝ) * a + 2 * b := by
  have hp : ∀ x ∈ starTerminals m,
      starCharge m hm a b x + (if x = anchor m hm then 2 * a else 0) =
        radius m a b x + a := by
    intro x hx
    by_cases he : x = anchor m hm
    · subst x
      simp [starCharge, anchor, radius, two_mul]
    · cases x with
      | none => simpa using hx
      | some y => simp [starCharge, he]
  have hs := Finset.sum_congr rfl hp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, radius_sum] at hs
  have he : (∑ x ∈ starTerminals m, if x = anchor m hm then 2 * a else 0) = 2 * a := by
    exact Finset.sum_ite_eq_of_mem' _ _ _ (anchor_mem m hm)
  rw [he] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, star_terminals_card, Nat.cast_add, Nat.cast_ofNat] at hs
  linarith

/-- Paper Theorem 5(a): the diameter of the extremal family. -/
theorem sharp_star_diameter (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IsDiameter (starDistance m a b) (starTerminals m) (2 * b) := by
  have hb : 0 ≤ b := le_trans ha hab
  have hr : ∀ x ∈ starTerminals m, radius m a b x ≤ b := by
    intro x hx
    rcases x with _ | (i | q)
    · simpa using hx
    · exact hab
    · exact le_refl b
  constructor
  · intro x hx y hy
    unfold starDistance
    split_ifs
    · linarith
    · linarith [hr x hx, hr y hy]
  · refine ⟨some (.inr false), by simp, some (.inr true), by simp, ?_⟩
    simp [starDistance, radius, two_mul]

/-- Paper Theorem 5(b): the true terminal-only MST, for every topology. -/
theorem sharp_star_mst (m : ℕ) (hm : 0 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IsMST (starDistance m a b) (starTerminals m) (2 * (m : ℝ) * a + 2 * b) := by
  let d := starDistance m a b
  let w := starCharge m hm a b
  let r := anchor m hm
  have hd : DistanceLaw d := star_distance_law m ha (le_trans ha hab)
  have hw : ∀ x, 0 ≤ w x := by
    intro x
    dsimp [w]
    unfold starCharge
    split_ifs
    · exact le_refl 0
    · rcases x with _ | (i | q) <;> simp [radius] <;> linarith
  have hed : ∀ x ∈ starTerminals m, d r x = w x := by
    intro x hx
    by_cases he : x = r
    · subst x
      simp [d, w, r, starDistance, starCharge]
    · cases x with
      | none => simpa using hx
      | some y =>
          change starDistance m a b (anchor m hm) (some y) = starCharge m hm a b (some y)
          rw [starDistance, if_neg (Ne.symm he), starCharge, if_neg he]
          simp [anchor, radius, add_comm]
  have hc : ∀ x ∈ starTerminals m, ∀ y ∈ starTerminals m, x ≠ y → w y ≤ d x y := by
    intro x hx y hy hne
    have hax : a ≤ radius m a b x := by
      rcases x with _ | (i | q)
      · simpa using hx
      · exact le_refl a
      · exact hab
    by_cases he : y = r
    · subst y
      simpa [w, r, starCharge] using hd.nonneg x r
    · cases y with
      | none => simpa using hy
      | some z =>
          dsimp [d, w]
          rw [starCharge, if_neg he, starDistance, if_neg hne]
          simpa [add_comm] using add_le_add_left hax (radius m a b (some z))
  constructor
  · rcases finite_star (d := d) r (starTerminals m) with ⟨t, _, hn, ht⟩
    refine ⟨t, ?_, ?_⟩
    · simpa [r, Finset.insert_eq_of_mem (anchor_mem m hm)] using hn
    · rw [ht, Finset.sum_congr rfl hed]
      exact star_charge_sum m hm a b
  · intro t ht
    have hr : r ∈ t.nodes := by simpa [ht, r] using anchor_mem m hm
    have h := t.cover_charge hd w hw (by simpa [ht] using hc) r hr
    rw [ht] at h
    have hs : (∑ x ∈ starTerminals m, w x) = 2 * (m : ℝ) * a + 2 * b :=
      star_charge_sum m hm a b
    rw [hs] at h
    simpa [w, r, starCharge] using h

/-- Paper Theorem 5(c): an actual star attains the universal lower bound. -/
theorem sharp_star_optimum (m : ℕ) (hm : 0 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IsSteinerOptimum (starDistance m a b) (starTerminals m) ((m : ℝ) * a + 2 * b) := by
  have hd := star_distance_law m ha (le_trans ha hab)
  have hM := sharp_star_mst m hm ha hab
  have hD := sharp_star_diameter m ha hab
  constructor
  · rcases finite_star (d := starDistance m a b) none (starTerminals m) with ⟨t, _, hn, hc⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hn]
      exact Finset.subset_insert _ _
    · rw [hc]
      have he : ∀ x ∈ starTerminals m,
          starDistance m a b none x = radius m a b x := by
        intro x hx
        have hx' : x ≠ none := (mem_starTerminals m x).1 hx
        simp [starDistance, Ne.symm hx', radius]
      rw [Finset.sum_congr rfl he]
      exact radius_sum m a b
  · intro t ht
    have h := mst_diameter_bound hd hM hD t ht
    unfold certificate at h
    linarith

/-- Paper Theorem 6: every feasible positive-diameter triple (k,M,D), k=m+2,
is attained by the extremal pseudometric family. Zero radii are allowed. -/
theorem sharp_parameters (m : ℕ) (hm : 0 < m) (M D : ℝ)
    (hD : 0 ≤ D) (hlo : D ≤ M) (hhi : M ≤ ((m : ℝ) + 1) * D) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      IsMST (starDistance m a b) (starTerminals m) M ∧
      IsDiameter (starDistance m a b) (starTerminals m) D ∧
      IsSteinerOptimum (starDistance m a b) (starTerminals m) (certificate M D) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let a : ℝ := (M - D) / (2 * m)
  let b : ℝ := D / 2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hlo) (by positivity)
  have hab : a ≤ b := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).2
    dsimp [b]
    nlinarith
  have hma : 2 * (m : ℝ) * a = M - D := by
    dsimp [a]
    field_simp [ne_of_gt hm']
    <;> ring
  have hmb : 2 * b = D := by dsimp [b]; ring
  refine ⟨a, b, ha, hab, ?_, ?_, ?_⟩
  · have h := sharp_star_mst m hm ha hab
    convert h using 1 <;> linarith
  · have h := sharp_star_diameter m ha hab
    simpa [hmb] using h
  · have h := sharp_star_optimum m hm ha hab
    convert h using 1
    unfold certificate
    linarith

end MSTCertificatesReplay
-- END REPLAY Stars.lean

-- BEGIN REPLAY Images.lean
namespace MSTCertificatesReplay

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

@[simp] theorem Tree.map_root (f : α → β) (t : Tree α) :
    (t.map f).root = f t.root := by
  induction t <;> simp_all [Tree.map, Tree.root]

@[simp] theorem Tree.map_nodes (f : α → β) (t : Tree α) :
    (t.map f).nodes = t.nodes.image f := by
  induction t <;> simp_all [Tree.map, Tree.nodes, Finset.image_union]

theorem Tree.map_cost_of (f : α → β) (da : α → α → ℝ) (db : β → β → ℝ)
    (t : Tree α) :
    (∀ x ∈ t.nodes, ∀ y ∈ t.nodes, db (f x) (f y) = da x y) →
    (t.map f).cost db = t.cost da := by
  induction t with
  | tip a => intro _; rfl
  | graft t u ih₁ ih₂ =>
      intro h
      have ht := ih₁ (by
        intro x hx y hy
        exact h x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
      have hu := ih₂ (by
        intro x hx y hy
        exact h x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
      have he := h t.root (Finset.mem_union_left _ t.root_mem)
        u.root (Finset.mem_union_right _ u.root_mem)
      simp only [Tree.map, Tree.cost, Tree.map_root, ht, hu, he]

/-- Attach a new leaf at any existing vertex, preserving the old root and all
old edges. This is used to restore repeated terminal labels at zero cost. -/
theorem Tree.add_leaf (d : α → α → ℝ) (t : Tree α) :
    ∀ a ∈ t.nodes, ∀ b : α, ∃ u : Tree α,
      u.root = t.root ∧ u.nodes = insert b t.nodes ∧ u.cost d = t.cost d + d a b := by
  induction t with
  | tip x =>
      intro a ha b
      have he : a = x := by simpa [Tree.nodes] using ha
      subst a
      refine ⟨Tree.graft (Tree.tip x) (Tree.tip b), rfl, ?_, ?_⟩
      · ext z
        simp [Tree.nodes, or_comm]
      · simp [Tree.cost, Tree.root]
  | graft t v ih₁ ih₂ =>
      intro a ha b
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases ih₁ a ha b with ⟨u, hr, hn, hc⟩
        refine ⟨Tree.graft u v, hr, ?_, ?_⟩
        · ext z
          simp [Tree.nodes, hn, or_assoc]
        · simp only [Tree.cost, hr, hc]
          ring
      · rcases ih₂ a ha b with ⟨u, hr, hn, hc⟩
        refine ⟨Tree.graft t u, rfl, ?_, ?_⟩
        · ext z
          simp [Tree.nodes, hn, or_assoc, or_left_comm, or_comm]
        · simp only [Tree.cost, hr, hc]
          ring

theorem Tree.zero_saturate {d : α → α → ℝ} (hd : DistanceLaw d)
    (t : Tree α) (S : Finset α) :
    (∀ x ∈ S, ∃ y ∈ t.nodes, d x y = 0) →
    ∃ u : Tree α, u.nodes = t.nodes ∪ S ∧ u.cost d = t.cost d := by
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨t, by simp, rfl⟩
  | @insert x S hx ih =>
      intro h
      rcases ih (fun z hz => h z (Finset.mem_insert_of_mem hz)) with ⟨u, hn, hc⟩
      rcases h x (Finset.mem_insert_self _ _) with ⟨y, hy, hxy⟩
      have hy' : y ∈ u.nodes := by rw [hn]; exact Finset.mem_union_left _ hy
      rcases u.add_leaf d y hy' x with ⟨v, _, hv, he⟩
      refine ⟨v, ?_, ?_⟩
      · rw [hv, hn]
        ext z
        simp [or_assoc, or_left_comm, or_comm]
      · rw [he, hc, hd.symm y x, hxy, add_zero]

/-- Paper Lemma 7: an isometric image preserves the terminal MST value even
when different terminal labels map to the same string. -/
theorem mst_isometric_image {da : α → α → ℝ} {db : β → β → ℝ}
    (hda : DistanceLaw da) (hdb : DistanceLaw db) (f : α → β)
    (hf : ∀ x y, db (f x) (f y) = da x y) {S : Finset α} {M : ℝ}
    (hM : IsMST da S M) : IsMST db (S.image f) M := by
  classical
  rcases hM.1 with ⟨t₀, ht₀, hc₀⟩
  let g : β → α := fun y =>
    if h : y ∈ S.image f then Classical.choose (Finset.mem_image.mp h) else t₀.root
  have hg : ∀ y ∈ S.image f, g y ∈ S ∧ f (g y) = y := by
    intro y hy
    dsimp [g]
    rw [dif_pos hy]
    exact Classical.choose_spec (Finset.mem_image.mp hy)
  constructor
  · refine ⟨t₀.map f, by simp [ht₀], ?_⟩
    rw [t₀.map_cost_of f da db (fun x _ y _ => hf x y), hc₀]
  · intro t ht
    let v := t.map g
    have hv : v.nodes ⊆ S := by
      intro x hx
      rw [Tree.map_nodes] at hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, he⟩
      subst x
      exact (hg y (ht ▸ hy)).1
    have hc : v.cost da = t.cost db := by
      apply t.map_cost_of g db da
      intro x hx y hy
      rw [← hf (g x) (g y), (hg x (ht ▸ hx)).2, (hg y (ht ▸ hy)).2]
    have hz : ∀ x ∈ S, ∃ y ∈ v.nodes, da x y = 0 := by
      intro x hx
      have hfx : f x ∈ S.image f := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      refine ⟨g (f x), ?_, ?_⟩
      · rw [Tree.map_nodes]
        exact Finset.mem_image.mpr ⟨f x, ht.symm ▸ hfx, rfl⟩
      · rw [← hf x (g (f x)), (hg (f x) hfx).2, hdb.self]
    rcases v.zero_saturate hda S hz with ⟨u, hu, huc⟩
    have hu' : u.nodes = S := by simpa [Finset.union_eq_right.mpr hv] using hu
    have h := hM.2 u hu'
    simpa [huc, hc] using h

theorem diameter_isometric_image {da : α → α → ℝ} {db : β → β → ℝ}
    (f : α → β) (hf : ∀ x y, db (f x) (f y) = da x y)
    {S : Finset α} {D : ℝ} (hD : IsDiameter da S D) :
    IsDiameter db (S.image f) D := by
  constructor
  · intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rw [hf]
    exact hD.1 x hx y hy
  · rcases hD.2 with ⟨a, ha, b, hb, he⟩
    exact ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      f b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by rw [hf, he]⟩

end MSTCertificatesReplay
-- END REPLAY Images.lean

-- BEGIN REPLAY Edits.lean
namespace MSTCertificatesReplay

variable {α : Type*}

theorem edit_spec (s t : List α) : EditWalk s t (editNatDistance s t) := by
  classical
  exact Nat.find_spec (edit_connected s t)

theorem edit_minimal {s t : List α} {n : ℕ} (h : EditWalk s t n) :
    editNatDistance s t ≤ n := by
  classical
  exact Nat.find_min' (edit_connected s t) h

@[simp] theorem editNat_self (s : List α) : editNatDistance s s = 0 :=
  Nat.eq_zero_of_le_zero (edit_minimal (EditWalk.refl s))

theorem editNat_symm (s t : List α) : editNatDistance s t = editNatDistance t s := by
  exact Nat.le_antisymm (edit_minimal (edit_spec t s).reverse)
    (edit_minimal (edit_spec s t).reverse)

theorem editNat_triangle (s t u : List α) :
    editNatDistance s u ≤ editNatDistance s t + editNatDistance t u :=
  edit_minimal (EditWalk.trans (edit_spec s t) (edit_spec t u))

/-- The distance used in the examples is proved to satisfy the hypotheses of
the general tree theorem directly from insertion/deletion scripts. -/
theorem edit_distance_law : DistanceLaw (editDistance (α := α)) := by
  constructor
  · intro s t; exact Nat.cast_nonneg _
  · intro s; simp [editDistance]
  · intro s t; dsimp [editDistance]; exact_mod_cast editNat_symm s t
  · intro s t u; dsimp [editDistance]; exact_mod_cast editNat_triangle s t u

theorem EditWalk.length_le {s t : List α} {n : ℕ} (h : EditWalk s t n) :
    s.length ≤ t.length + n := by
  induction h with
  | refl s => simp
  | erase u a v => simp only [List.length_append, List.length_cons]; omega
  | insert u a v => simp only [List.length_append, List.length_cons]; omega
  | trans _ _ ih₁ ih₂ => omega

@[simp] theorem editNat_empty (s : List α) : editNatDistance s [] = s.length := by
  apply Nat.le_antisymm
  · exact edit_minimal (EditWalk.to_empty s)
  · simpa using (edit_spec s []).length_le

theorem edit_delete_insert_bound (s t : List α) :
    editNatDistance s t ≤ s.length + t.length :=
  edit_minimal (EditWalk.trans (EditWalk.to_empty s) (EditWalk.to_empty t).reverse)

theorem EditWalk.signedCount_le [DecidableEq α] (a : α) {s t : List α} {n : ℕ}
    (h : EditWalk s t n) : signedCount a s ≤ signedCount a t + (n : ℤ) := by
  induction h with
  | refl s => simp
  | erase u b v =>
      by_cases hb : b = a
      · subst b
        simp [signedCount, List.map_append, List.sum_append] <;> omega
      · simp [signedCount, List.map_append, List.sum_append, hb] <;> omega
  | insert u b v =>
      by_cases hb : b = a
      · subst b
        simp [signedCount, List.map_append, List.sum_append] <;> omega
      · simp [signedCount, List.map_append, List.sum_append, hb] <;> omega
  | trans _ _ ih₁ ih₂ =>
      push_cast
      omega

/-- Paper Theorem 8: actual edit distance between distinct-letter homopolymers. -/
theorem homopolymer_distance [DecidableEq α] (a b : α) (hne : a ≠ b) (p q : ℕ) :
    editNatDistance (List.replicate p a) (List.replicate q b) = p + q := by
  apply Nat.le_antisymm
  · simpa using edit_delete_insert_bound (List.replicate p a) (List.replicate q b)
  · have h := (edit_spec (List.replicate p a) (List.replicate q b)).signedCount_le a
    have hb : b ≠ a := Ne.symm hne
    simp [signedCount, List.map_replicate, List.sum_replicate, hb] at h
    have h' : (p : ℤ) + (q : ℤ) ≤
        (editNatDistance (List.replicate p a) (List.replicate q b) : ℤ) := by omega
    exact_mod_cast h'

theorem radius_length (m a b : ℕ) (x : StarLeaf m) :
    (leafLength m a b x : ℝ) = radius m a b (some x) := by
  cases x <;> rfl

/-- Paper Theorem 8: the complete extremal pseudometric is realized by strings,
including the empty ancestral centre. At zero radii the map need not be injective. -/
theorem homopolymer_isometry (m a b : ℕ) (x y : StarPoint m) :
    editDistance (homopolymerWord m a b x) (homopolymerWord m a b y) =
      starDistance m a b x y := by
  cases x with
  | none =>
      cases y with
      | none => simp [homopolymerWord, editDistance, starDistance]
      | some y =>
          rw [homopolymerWord, homopolymerWord, editDistance,
            editNat_symm, editNat_empty]
          simp [starDistance, radius, radius_length]
  | some x =>
      cases y with
      | none =>
          rw [homopolymerWord, homopolymerWord, editDistance, editNat_empty]
          simp [starDistance, radius, radius_length]
      | some y =>
          by_cases hxy : x = y
          · subst y
            simp [editDistance, starDistance]
          · have hne : (some x : StarPoint m) ≠ some y := by simpa using hxy
            rw [homopolymerWord, homopolymerWord, editDistance,
              homopolymer_distance x y hxy]
            simp [starDistance, hne, Nat.cast_add, radius_length]

/-- Paper Theorem 8(a): the computed MST is the actual MST of the strings,
including duplicate empty words at a=0. -/
theorem homopolymer_mst (m : ℕ) (hm : 0 < m) (a b : ℕ) (hab : a ≤ b) :
    IsMST editDistance ((starTerminals m).image (homopolymerWord m a b))
      (2 * (m : ℝ) * (a : ℝ) + 2 * (b : ℝ)) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mst_isometric_image
    (star_distance_law m (Nat.cast_nonneg a) (Nat.cast_nonneg b))
    edit_distance_law (homopolymerWord m a b) (homopolymer_isometry m a b)
    (sharp_star_mst m hm (Nat.cast_nonneg a) hab')

theorem homopolymer_diameter (m a b : ℕ) (hab : a ≤ b) :
    IsDiameter editDistance ((starTerminals m).image (homopolymerWord m a b))
      (2 * (b : ℝ)) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact diameter_isometric_image (homopolymerWord m a b) (homopolymer_isometry m a b)
    (sharp_star_diameter m (Nat.cast_nonneg a) hab')

/-- Paper Theorem 8(b): the bound is attained in the full space of ancestral
strings, not merely in an abstract tree metric or a restricted label set. -/
theorem homopolymer_optimum (m : ℕ) (hm : 0 < m) (a b : ℕ) (hab : a ≤ b) :
    IsSteinerOptimum editDistance ((starTerminals m).image (homopolymerWord m a b))
      ((m : ℝ) * (a : ℝ) + 2 * (b : ℝ)) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hM := homopolymer_mst m hm a b hab
  have hD := homopolymer_diameter m a b hab
  have hstar := sharp_star_optimum m hm (Nat.cast_nonneg a) hab'
  constructor
  · rcases hstar.1 with ⟨t, ht, hc⟩
    refine ⟨t.map (homopolymerWord m a b), ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [Tree.map_nodes]
      exact Finset.mem_image.mpr ⟨x, ht hx, rfl⟩
    · rw [t.map_cost_of (homopolymerWord m a b) (starDistance m a b) editDistance
        (fun x _ y _ => homopolymer_isometry m a b x y), hc]
  · intro t ht
    have h := mst_diameter_bound edit_distance_law hM hD t ht
    unfold certificate at h
    linarith

end MSTCertificatesReplay
-- END REPLAY Edits.lean

-- BEGIN REPLAY Cuts.lean
open scoped BigOperators

namespace MSTCertificatesReplay

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

theorem cutStep_triangle (c : α → Bool) (a b z : α) :
    cutStep c a z ≤ cutStep c a b + cutStep c b z := by
  by_cases haz : c a = c z
  · simp [cutStep, haz]
  · by_cases hab : c a = c b
    · have hbz : c b ≠ c z := fun h => haz (hab.trans h)
      simp [cutStep, haz, hab, hbz]
    · simp [cutStep, haz, hab]

theorem Route.crossings_endpoints {a b : α} (p : Route a b) (c : α → Bool) :
    cutStep c a b ≤ p.crossings c := by
  induction p with
  | nil a => simp [cutStep, Route.crossings]
  | @step a z b p ih =>
      have ht := cutStep_triangle c a z b
      simp only [Route.crossings]
      omega

theorem Route.crossings_via {a b : α} (p : Route a b) (c : α → Bool) :
    ∀ v ∈ p.nodes, cutStep c a v + cutStep c v b ≤ p.crossings c := by
  induction p with
  | nil a =>
      intro v hv
      have hv' : v = a := by simpa [Route.nodes] using hv
      subst v
      simp [cutStep, Route.crossings]
  | @step a z b p ih =>
      intro v hv
      rcases Finset.mem_insert.mp hv with he | hv
      · subst v
        simpa [cutStep] using (Route.step p : Route a b).crossings_endpoints c
      · have h := ih v hv
        have ht := cutStep_triangle c a z v
        simp only [Route.crossings]
        omega

/-- A walk covering both sides crosses a cut twice, except that different
endpoint sides save one crossing. -/
theorem Route.crossing_lower {a b : α} (p : Route a b) (c : α → Bool)
    (hs : ∃ x ∈ p.nodes, ∃ y ∈ p.nodes, c x ≠ c y) :
    2 ≤ p.crossings c + cutStep c a b := by
  rcases hs with ⟨x, hx, y, hy, hxy⟩
  by_cases hab : c a = c b
  · by_cases hax : c a = c x
    · have hay : c a ≠ c y := fun h => hxy (hax.symm.trans h)
      have hyb : c y ≠ c b := fun h => hay (hab.trans h.symm)
      have hv := p.crossings_via c y hy
      simp only [cutStep, if_neg hay, if_neg hyb] at hv
      simp only [cutStep, if_pos hab]
      omega
    · have hxb : c x ≠ c b := fun h => hax (hab.trans h.symm)
      have hv := p.crossings_via c x hx
      simp only [cutStep, if_neg hax, if_neg hxb] at hv
      simp only [cutStep, if_pos hab]
      omega
  · have he := p.crossings_endpoints c
    simp only [cutStep, if_neg hab] at he ⊢
    omega

theorem Route.cut_cost {a b : α} (p : Route a b)
    (c : ι → α → Bool) (w : ι → ℝ) :
    p.cost (cutMetric c w) = ∑ i, w i * (p.crossings (c i) : ℝ) := by
  induction p with
  | nil a => simp [Route.cost, Route.crossings]
  | @step a z b p ih =>
      simp only [Route.cost, Route.crossings, Nat.cast_add, mul_add, Finset.sum_add_distrib,
        cutMetric, ih]

theorem Route.residual_decomposition {a b : α} (p : Route a b)
    (d : α → α → ℝ) (c : ι → α → Bool) (w : ι → ℝ) :
    p.cost d = p.cost (residual d c w) + p.cost (cutMetric c w) := by
  induction p with
  | nil a => simp [Route.cost]
  | step p ih => simp only [Route.cost, residual]; linarith

theorem Route.cut_lower {a b : α} (p : Route a b)
    (c : ι → α → Bool) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, ∃ x ∈ p.nodes, ∃ y ∈ p.nodes, c i x ≠ c i y) :
    2 * (∑ i, w i) ≤ p.cost (cutMetric c w) + cutMetric c w a b := by
  have hh : ∀ i, 2 * w i ≤
      w i * (p.crossings (c i) : ℝ) + w i * (cutStep (c i) a b : ℝ) := by
    intro i
    have hn := p.crossing_lower (c i) (hs i)
    have hr : (2 : ℝ) ≤ (p.crossings (c i) : ℝ) + (cutStep (c i) a b : ℝ) := by
      exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_left hr (hw i)
    nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hh i)
  simpa [Finset.mul_sum, Finset.sum_add_distrib, Route.cut_cost, cutMetric] using hsum

/-- Paper Theorem 9: a finite-cut residual-MST certificate. The residual need
not satisfy the triangle inequality; shortcutting uses only the original metric. -/
theorem split_certificate_bound {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w) {N : ℝ} (hN : IsMST (residual d c w) S N)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) (t : Tree α) (ht : S ⊆ t.nodes) :
    splitCertificate d c w N a b ≤ t.cost d := by
  rcases t.open_walk hd a (ht ha) b (ht hb) with ⟨p, hp, hpCost⟩
  rcases p.shortcut hd S ha hb (Finset.Subset.trans ht hp) with ⟨q, hq, hqCost⟩
  have hr := hN.2 q.asTree (by simpa using hq)
  rw [Route.asTree_cost] at hr
  have hs : ∀ i, ∃ x ∈ q.nodes, ∃ y ∈ q.nodes, c i x ≠ c i y := by
    intro i
    simpa [hq] using hc.splits i
  have hcut := q.cut_lower c w hc.nonnegative hs
  have hdecomp := q.residual_decomposition d c w
  unfold splitCertificate
  linarith

/-- Paper Theorem 9, maximum-residual form used by the certificate checker. -/
theorem split_diameter_certificate {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w) {N R : ℝ}
    (hN : IsMST (residual d c w) S N) (hR : IsDiameter (residual d c w) S R)
    (t : Tree α) (ht : S ⊆ t.nodes) :
    (∑ i, w i) + (N + R) / 2 ≤ t.cost d := by
  rcases hR.2 with ⟨a, ha, b, hb, he⟩
  have h := split_certificate_bound hd c w hc hN a b ha hb t ht
  unfold splitCertificate at h
  unfold residual at he
  linarith

theorem Tree.zero_cost_of (d : α → α → ℝ) (t : Tree α) :
    (∀ x ∈ t.nodes, ∀ y ∈ t.nodes, d x y = 0) → t.cost d = 0 := by
  induction t with
  | tip a => intro _; rfl
  | graft t u ih₁ ih₂ =>
      intro h
      have ht := ih₁ (by
        intro x hx y hy
        exact h x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
      have hu := ih₂ (by
        intro x hx y hy
        exact h x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
      have he := h t.root (Finset.mem_union_left _ t.root_mem)
        u.root (Finset.mem_union_right _ u.root_mem)
      simp [Tree.cost, ht, hu, he]

theorem zero_mst (d : α → α → ℝ) (S : Finset α) (hne : S.Nonempty)
    (hd : ∀ x ∈ S, ∀ y ∈ S, d x y = 0) : IsMST d S 0 := by
  constructor
  · rcases hne with ⟨a, ha⟩
    rcases finite_star (d := d) a S with ⟨t, _, ht, hc⟩
    refine ⟨t, by simpa [Finset.insert_eq_of_mem ha] using ht, ?_⟩
    rw [hc]
    exact Finset.sum_eq_zero (fun x hx => hd a ha x hx)
  · intro t ht
    have h := t.zero_cost_of d (by simpa [ht] using hd)
    simp [h]

/-- Paper Corollary 10(a): exact cut decomposition gives the total cut weight
as a certified lower bound. This does not assume ancestral strings exist. -/
theorem exact_cut_lower_bound {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (hne : S.Nonempty) (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w)
    (he : ∀ x ∈ S, ∀ y ∈ S, d x y = cutMetric c w x y)
    (t : Tree α) (ht : S ⊆ t.nodes) : (∑ i, w i) ≤ t.cost d := by
  rcases hne with ⟨a, ha⟩
  have hz : IsMST (residual d c w) S 0 := zero_mst _ S ⟨a, ha⟩ (by
    intro x hx y hy
    simp [residual, he x hx y hy])
  have h := split_certificate_bound hd c w hc hz a a ha ha t ht
  unfold splitCertificate at h
  rw [he a ha a ha] at h
  linarith

/-- Paper Corollary 10(b): an actual realizing tree is the extra hypothesis
needed to conclude exact evolutionary-tree optimality. -/
theorem exact_cut_realization {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (hne : S.Nonempty) (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w)
    (he : ∀ x ∈ S, ∀ y ∈ S, d x y = cutMetric c w x y)
    (t : Tree α) (ht : S ⊆ t.nodes) (hw : t.cost d = ∑ i, w i) :
    IsSteinerOptimum d S (∑ i, w i) := by
  exact ⟨⟨t, ht, hw⟩, fun u hu => exact_cut_lower_bound hd hne c w hc he u hu⟩

end MSTCertificatesReplay
-- END REPLAY Cuts.lean

namespace MSTCertificatesChallenge

open MSTCertificatesReplay
open scoped BigOperators

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 1. -/
theorem tree_open_walk (hd : DistanceLaw d) (t : MSTCertificatesReplay.Tree α) :
    ∀ a ∈ t.nodes, ∀ b ∈ t.nodes, ∃ p : Route a b,
      t.nodes ⊆ p.nodes ∧ p.cost d ≤ 2 * t.cost d - d a b := by
  exact MSTCertificatesReplay.Tree.open_walk hd t

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 2, endpoints. -/
theorem mst_endpoint_bound (hd : DistanceLaw d) {S : Finset α} {M : ℝ}
    (hM : IsMST d S M) (t : MSTCertificatesReplay.Tree α) (hS : S ⊆ t.nodes)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) :
    M + d a b ≤ 2 * t.cost d := by
  exact MSTCertificatesReplay.mst_endpoint_bound hd hM t hS a b ha hb

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 2, diameter. -/
theorem mst_diameter_bound (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (t : MSTCertificatesReplay.Tree α) (hS : S ⊆ t.nodes) : certificate M D ≤ t.cost d := by
  exact MSTCertificatesReplay.mst_diameter_bound hd hM hD t hS

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Corollary 3, star comparison. -/
theorem mst_star_upper (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D) :
    M ≤ ((S.card : ℝ) - 1) * D := by
  exact MSTCertificatesReplay.mst_star_upper hd hM hD

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Corollary 3, certified ratio. -/
theorem certified_ratio (hd : DistanceLaw d) {S : Finset α} {M D W : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (hW : IsSteinerOptimum d S W) (hpos : 0 < M + D) :
    0 < W ∧ M / W ≤ ratioCertificate M D := by
  exact MSTCertificatesReplay.certified_ratio hd hM hD hW hpos

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Corollary 3, prior bound. -/
theorem ratio_improves_prior (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (hk : 2 ≤ S.card) (hpos : 0 < M + D) :
    ratioCertificate M D ≤ 2 * ((S.card : ℝ) - 1) / (S.card : ℝ) := by
  exact MSTCertificatesReplay.ratio_improves_prior hd hM hD hk hpos

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Corollary 3, strictness. -/
theorem ratio_strict_iff {k M D : ℝ} (hk : 0 < k) (hpos : 0 < M + D) :
    ratioCertificate M D < 2 * (k - 1) / k ↔ M < (k - 1) * D := by
  exact MSTCertificatesReplay.ratio_strict_iff hk hpos

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Corollary 3, exactness. -/
theorem mst_is_optimal_of_diameter (hd : DistanceLaw d) {S : Finset α} {M : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S M) : IsSteinerOptimum d S M := by
  exact MSTCertificatesReplay.mst_is_optimal_of_diameter hd hM hD

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 4. -/
theorem endpoint_path_certificate (hd : DistanceLaw d) {S : Finset α}
    {a b : α} {H : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hH : PathLowerBound d S a b H) (t : MSTCertificatesReplay.Tree α) (ht : S ⊆ t.nodes) :
    (H + d a b) / 2 ≤ t.cost d := by
  exact MSTCertificatesReplay.endpoint_path_certificate hd ha hb hH t ht

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 5, pseudometric. -/
theorem star_distance_law (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    DistanceLaw (starDistance m a b) := by
  exact MSTCertificatesReplay.star_distance_law m ha hb

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 5, diameter. -/
theorem sharp_star_diameter (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IsDiameter (starDistance m a b) (starTerminals m) (2 * b) := by
  exact MSTCertificatesReplay.sharp_star_diameter m ha hab

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 5, MST. -/
theorem sharp_star_mst (m : ℕ) (hm : 0 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IsMST (starDistance m a b) (starTerminals m) (2 * (m : ℝ) * a + 2 * b) := by
  exact MSTCertificatesReplay.sharp_star_mst m hm ha hab

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 5, optimum. -/
theorem sharp_star_optimum (m : ℕ) (hm : 0 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IsSteinerOptimum (starDistance m a b) (starTerminals m) ((m : ℝ) * a + 2 * b) := by
  exact MSTCertificatesReplay.sharp_star_optimum m hm ha hab

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 6. -/
theorem sharp_parameters (m : ℕ) (hm : 0 < m) (M D : ℝ)
    (hD : 0 ≤ D) (hlo : D ≤ M) (hhi : M ≤ ((m : ℝ) + 1) * D) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      IsMST (starDistance m a b) (starTerminals m) M ∧
      IsDiameter (starDistance m a b) (starTerminals m) D ∧
      IsSteinerOptimum (starDistance m a b) (starTerminals m) (certificate M D) := by
  exact MSTCertificatesReplay.sharp_parameters m hm M D hD hlo hhi

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Lemma 7, MST. -/
theorem mst_isometric_image {da : α → α → ℝ} {db : β → β → ℝ}
    (hda : DistanceLaw da) (hdb : DistanceLaw db) (f : α → β)
    (hf : ∀ x y, db (f x) (f y) = da x y) {S : Finset α} {M : ℝ}
    (hM : IsMST da S M) : IsMST db (S.image f) M := by
  exact MSTCertificatesReplay.mst_isometric_image hda hdb f hf hM

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Lemma 7, diameter. -/
theorem diameter_isometric_image {da : α → α → ℝ} {db : β → β → ℝ}
    (f : α → β) (hf : ∀ x y, db (f x) (f y) = da x y)
    {S : Finset α} {D : ℝ} (hD : IsDiameter da S D) :
    IsDiameter db (S.image f) D := by
  exact MSTCertificatesReplay.diameter_isometric_image f hf hD

end

section
variable {α : Type*}

/-- Theorem 8, edit metric. -/
theorem edit_distance_law : DistanceLaw (editDistance (α := α)) := by
  exact MSTCertificatesReplay.edit_distance_law

end

section
variable {α : Type*}

/-- Theorem 8, empty string. -/
theorem editNat_empty (s : List α) : editNatDistance s [] = s.length := by
  exact MSTCertificatesReplay.editNat_empty s

end

section
variable {α : Type*}

/-- Theorem 8, distance. -/
theorem homopolymer_distance [DecidableEq α] (a b : α) (hne : a ≠ b) (p q : ℕ) :
    editNatDistance (List.replicate p a) (List.replicate q b) = p + q := by
  exact MSTCertificatesReplay.homopolymer_distance a b hne p q

end

section
variable {α : Type*}

/-- Theorem 8, realization. -/
theorem homopolymer_isometry (m a b : ℕ) (x y : StarPoint m) :
    editDistance (homopolymerWord m a b x) (homopolymerWord m a b y) =
      starDistance m a b x y := by
  exact MSTCertificatesReplay.homopolymer_isometry m a b x y

end

section
variable {α : Type*}

/-- Theorem 8, actual MST. -/
theorem homopolymer_mst (m : ℕ) (hm : 0 < m) (a b : ℕ) (hab : a ≤ b) :
    IsMST editDistance ((starTerminals m).image (homopolymerWord m a b))
      (2 * (m : ℝ) * (a : ℝ) + 2 * (b : ℝ)) := by
  exact MSTCertificatesReplay.homopolymer_mst m hm a b hab

end

section
variable {α : Type*}

/-- Theorem 8, actual diameter. -/
theorem homopolymer_diameter (m a b : ℕ) (hab : a ≤ b) :
    IsDiameter editDistance ((starTerminals m).image (homopolymerWord m a b))
      (2 * (b : ℝ)) := by
  exact MSTCertificatesReplay.homopolymer_diameter m a b hab

end

section
variable {α : Type*}

/-- Theorem 8, actual optimum. -/
theorem homopolymer_optimum (m : ℕ) (hm : 0 < m) (a b : ℕ) (hab : a ≤ b) :
    IsSteinerOptimum editDistance ((starTerminals m).image (homopolymerWord m a b))
      ((m : ℝ) * (a : ℝ) + 2 * (b : ℝ)) := by
  exact MSTCertificatesReplay.homopolymer_optimum m hm a b hab

end

section
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Theorem 9. -/
theorem split_certificate_bound {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w) {N : ℝ} (hN : IsMST (residual d c w) S N)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) (t : MSTCertificatesReplay.Tree α) (ht : S ⊆ t.nodes) :
    splitCertificate d c w N a b ≤ t.cost d := by
  exact MSTCertificatesReplay.split_certificate_bound hd c w hc hN a b ha hb t ht

end

section
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Theorem 9, residual diameter. -/
theorem split_diameter_certificate {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w) {N R : ℝ}
    (hN : IsMST (residual d c w) S N) (hR : IsDiameter (residual d c w) S R)
    (t : MSTCertificatesReplay.Tree α) (ht : S ⊆ t.nodes) :
    (∑ i, w i) + (N + R) / 2 ≤ t.cost d := by
  exact MSTCertificatesReplay.split_diameter_certificate hd c w hc hN hR t ht

end

section
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Corollary 10, metric lower bound. -/
theorem exact_cut_lower_bound {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (hne : S.Nonempty) (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w)
    (he : ∀ x ∈ S, ∀ y ∈ S, d x y = cutMetric c w x y)
    (t : MSTCertificatesReplay.Tree α) (ht : S ⊆ t.nodes) : (∑ i, w i) ≤ t.cost d := by
  exact MSTCertificatesReplay.exact_cut_lower_bound hd hne c w hc he t ht

end

section
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Corollary 10, actual realization. -/
theorem exact_cut_realization {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (hne : S.Nonempty) (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w)
    (he : ∀ x ∈ S, ∀ y ∈ S, d x y = cutMetric c w x y)
    (t : MSTCertificatesReplay.Tree α) (ht : S ⊆ t.nodes) (hw : t.cost d = ∑ i, w i) :
    IsSteinerOptimum d S (∑ i, w i) := by
  exact MSTCertificatesReplay.exact_cut_realization hd hne c w hc he t ht hw

end

end MSTCertificatesChallenge
