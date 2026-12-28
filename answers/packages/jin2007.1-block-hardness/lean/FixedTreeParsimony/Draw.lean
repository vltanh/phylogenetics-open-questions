module

public import FixedTreeParsimony.Wiring

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

def tags : Vertex → Option ℕ := Sum.elim (fun _ => none) some

def mark (k i : ℕ) : Vertex := Sum.inl (List.replicate k true ++ false :: List.replicate i true)

@[simp] theorem mark_eq {k i m j : ℕ} : mark k i = mark m j ↔ k = m ∧ i = j := by
  simp only [mark, Sum.inl.injEq]
  induction k generalizing m with
  | zero =>
    cases m with
    | zero =>
      simp only [List.replicate_zero,List.nil_append,List.cons.injEq]
      exact ⟨fun h => ⟨trivial, by simpa using congrArg List.length h.2⟩,by simp⟩
    | succ m => simp [List.replicate_succ]
  | succ k ih =>
    cases m <;> simp [List.replicate_succ,ih]

@[simp] theorem tags_mark (k i : ℕ) : tags (mark k i) = none := rfl
@[simp] theorem tags_tip (x : ℕ) : tags (.inr x) = some x := rfl
@[simp] theorem mark_tip (k i x : ℕ) : mark k i ≠ .inr x := by simp [mark]
@[simp] theorem tip_mark (x k i : ℕ) : (.inr x : Vertex) ≠ mark k i := by simp [mark]

/-- A drawing names its branch vertices and records each edge's subdivision list. -/
inductive Draw where
  | tip (x : ℕ)
  | join (root : Vertex) (p : List Vertex) (l : Draw) (q : List Vertex) (r : Draw)

namespace Draw

def top : Draw → Vertex
  | .tip x => .inr x
  | .join x _ _ _ _ => x

def erase : Draw → Tree
  | .tip x => .leaf x
  | .join _ _ l _ r => .fork l.erase r.erase

def nodes : Draw → List Vertex
  | .tip x => [.inr x]
  | .join x p l q r => x :: ((p ++ l.nodes) ++ (q ++ r.nodes))

def mids : Draw → List Vertex
  | .tip _ => []
  | .join _ p l q r => (p ++ l.mids) ++ (q ++ r.mids)

def arcs : Draw → Finset Arc
  | .tip _ => ∅
  | .join x p l q r =>
    (line x (p ++ [l.top]) ∪ l.arcs) ∪ (line x (q ++ [r.top]) ∪ r.arcs)

def clean : Draw → Prop
  | .tip _ => True
  | .join x p l q r =>
    tags x = none ∧ (∀ u ∈ p, tags u = none) ∧ (∀ u ∈ q, tags u = none) ∧
    l.clean ∧ r.clean

def center : Draw → Address → Vertex
  | .tip x, _ => .inr x
  | .join x _ _ _ _, [] => x
  | .join _ _ l _ _, false :: u => l.center u
  | .join _ _ _ _ r, true :: u => r.center u

def inner : Draw → Edge → List Vertex
  | .join _ p _ _ _, ([],[false]) => p
  | .join _ _ _ q _, ([],[true]) => q
  | .join _ _ l _ _, (false::u,false::v) => l.inner (u,v)
  | .join _ _ _ _ r, (true::u,true::v) => r.inner (u,v)
  | _,_ => []

theorem center_root (d : Draw) : d.center [] = d.top := by cases d <;> rfl

def side {α : Type} (x y : α) (b : Bool) := if b then y else x

variable {x : Vertex} {p q : List Vertex} {l r : Draw}

theorem side_erase (l r : Draw) (b : Bool) :
    arm l.erase r.erase b = (side l r b).erase := by cases b <;> rfl

theorem center_branch (b : Bool) (u : Address) :
    (join x p l q r).center (b::u) = (side l r b).center u := by cases b <;> rfl

theorem inner_stem (b : Bool) :
    (join x p l q r).inner (stem b) = side p q b := by cases b <;> rfl

theorem inner_down (b : Bool) (e : Edge) :
    (join x p l q r).inner (down b e) = (side l r b).inner e := by cases b <;> rfl

def block (p : List Vertex) (l : Draw) (q : List Vertex) (r : Draw) (b : Bool) :=
  side p q b ++ (side l r b).nodes

structure Sep (x : Vertex) (p : List Vertex) (l : Draw) (q : List Vertex) (r : Draw) : Prop where
  root : ∀ b, x ∉ block p l q r b
  split : ∀ {b c u}, u ∈ block p l q r b → u ∈ block p l q r c → b = c
  good : ∀ b, (side p q b).Nodup ∧ (side l r b).nodes.Nodup ∧
    ∀ u ∈ side p q b, u ∉ (side l r b).nodes

theorem separation (h : (join x p l q r).nodes.Nodup) : Sep x p l q r := by
  simp only [nodes,List.nodup_cons,List.mem_append,List.nodup_append] at h
  constructor
  · intro b
    cases b <;> simp [block,side] <;> grind
  · intro b c u hb hc
    cases b <;> cases c <;> simp [block,side] at * <;> grind
  · intro b
    cases b <;> simp [side] <;> grind

theorem in_join {u : Vertex} {b : Bool} (hu : u ∈ block p l q r b) :
    u ∈ (join x p l q r).nodes := by
  cases b <;> simp [block, side, nodes] at * <;> grind

theorem in_join_iff {u : Vertex} :
    u ∈ (join x p l q r).nodes ↔ u = x ∨ ∃ b, u ∈ block p l q r b := by
  simp [block,side,nodes]
  grind

theorem in_arcs_iff {d : Arc} :
    d ∈ (join x p l q r).arcs ↔
    ∃ b, d ∈ line x (side p q b ++ [(side l r b).top]) ∨ d ∈ (side l r b).arcs := by
  simp [arcs,side,or_assoc]

theorem locate {d : Draw} {u : Vertex} :
    u ∈ d.mids ↔ ∃ e ∈ treeArcs d.erase, u ∈ d.inner e := by
  induction d with
  | tip z => simp [mids,erase]
  | join x p l q r il ir =>
    simp only [mids,List.mem_append,erase]
    constructor
    · rintro ((hu|hu)|(hu|hu))
      · exact ⟨_,stem_mem _ _ false,hu⟩
      · obtain ⟨e,he,h⟩ := il.mp hu
        exact ⟨down false e,down_mem.mpr he,h⟩
      · exact ⟨_,stem_mem _ _ true,hu⟩
      · obtain ⟨e,he,h⟩ := ir.mp hu
        exact ⟨down true e,down_mem.mpr he,h⟩
    · rintro ⟨e,he,h⟩
      rcases edge_cases he with ⟨b,rfl⟩ | ⟨b,f,hf,rfl⟩
      · cases b
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · cases b
        · exact Or.inl (Or.inr (il.mpr ⟨_,hf,h⟩))
        · exact Or.inr (Or.inr (ir.mpr ⟨_,hf,h⟩))

theorem wired (d : Draw) (hn : d.nodes.Nodup) (hc : d.clean) :
    ∃ z : Wiring d.erase d.nodes.toFinset d.arcs d.top tags,
      z.atV = d.center ∧ z.w = d.inner := by
  induction d with
  | tip i =>
    refine ⟨⟨center (.tip i), inner (.tip i),rfl,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
    · intro u hu v hv _
      simp [erase,addresses] at hu hv
      exact hu.trans hv.symm
    · intro u hu
      simp [erase,addresses] at hu
      simp [hu,center,nodes,erase,treeLabel]
    · simp [erase]
    · simp [erase]
    · simp [erase]
    · simp [arcs,erase]
    · simp [erase,nodes,addresses,center]
  | join x p l q r il ir =>
    let d := join x p l q r
    have h := separation hn
    obtain ⟨ht,hp,hq,hl,hr⟩ := hc
    have hs (b : Bool) :
        ∃ z : Wiring (side l r b).erase (side l r b).nodes.toFinset
          (side l r b).arcs (side l r b).top tags,
        z.atV = (side l r b).center ∧ z.w = (side l r b).inner := by
      cases b
      · exact il (h.good false).2.1 hl
      · exact ir (h.good true).2.1 hr
    choose z hz using hs
    have hu (b : Bool) {u : Address} (hu : u ∈ addresses (side l r b).erase) :
        (side l r b).center u ∈ (side l r b).nodes ∧
        tags ((side l r b).center u) = treeLabel (side l r b).erase u := by
      simpa [(hz b).1] using (z b).node u hu
    have hm (b : Bool) {e : Edge} (he : e ∈ treeArcs (side l r b).erase)
        {v} (hv : v ∈ (side l r b).inner e) :
        v ∈ (side l r b).nodes ∧ tags v = none ∧
        ∀ u ∈ addresses (side l r b).erase, (side l r b).center u ≠ v := by
      simpa [(hz b).1] using (z b).mid e he v (by rw [(hz b).2]; exact hv)
    have hu' (b : Bool) {u : Address} (hh : u ∈ addresses (side l r b).erase) :
        (side l r b).center u ∈ block p l q r b :=
      List.mem_append_right _ (hu b hh).1
    have hin (b : Bool) {v} (hv : v ∈ block p l q r b) :
        x ≠ v ∧ v ∈ d.nodes.toFinset :=
      ⟨fun eq => h.root b (eq.symm ▸ hv),List.mem_toFinset.mpr (in_join hv)⟩
    have no (b : Bool) {v} (hv : v ∈ block p l q r b)
        (he : ∀ u ∈ addresses (side l r b).erase, (side l r b).center u ≠ v) :
        ∀ u ∈ addresses d.erase, d.center u ≠ v := by
      rintro (_|⟨c,u⟩) hw
      · exact (hin b hv).1
      rw [erase,addresses_branch,side_erase] at hw
      rw [center_branch]
      intro h'
      obtain rfl := h.split hv (h' ▸ hu' c hw)
      exact he u hw h'
    refine ⟨⟨center d, inner d,rfl,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
    · rintro (_|⟨b,u⟩) ha (_|⟨c,v⟩) hb he
      · rfl
      · change c::v ∈ addresses d.erase at hb
        rw [erase,addresses_branch,side_erase] at hb
        rw [center_branch] at he
        exact ((hin c (hu' c hb)).1 he).elim
      · change b::u ∈ addresses d.erase at ha
        rw [erase,addresses_branch,side_erase] at ha
        rw [center_branch] at he
        exact ((hin b (hu' b ha)).1 he.symm).elim
      · change b::u ∈ addresses d.erase at ha
        change c::v ∈ addresses d.erase at hb
        rw [erase,addresses_branch,side_erase] at ha hb
        rw [center_branch,center_branch] at he
        obtain rfl := h.split (hu' b ha) (he.symm ▸ hu' c hb)
        have eq := (z b).inj ha hb (by rw [(hz b).1]; exact he)
        rw [eq]
    · rintro (_|⟨b,u⟩) ha
      · exact ⟨by simp [d,nodes,center],ht⟩
      rw [erase,addresses_branch,side_erase] at ha
      rw [center_branch,erase,treeLabel_branch,side_erase]
      exact ⟨(hin b (hu' b ha)).2,(hu b ha).2⟩
    · intro e he
      rcases edge_cases he with ⟨b,rfl⟩|⟨b,f,hf,rfl⟩
      · exact inner_stem b ▸ (h.good b).1
      · rw [inner_down,←(hz b).2]
        exact (z b).nodup f (by rw [←side_erase]; exact hf)
    · intro e he v hv
      rcases edge_cases he with ⟨b,rfl⟩|⟨b,f,hf,rfl⟩
      · rw [inner_stem] at hv
        have hb : v ∈ block p l q r b := List.mem_append_left _ hv
        refine ⟨(hin b hb).2, ?_, no b hb ?_⟩
        · cases b
          · exact hp _ hv
          · exact hq _ hv
        · intro u ha he
          exact (h.good b).2.2 _ hv (he ▸ (hu b ha).1)
      · rw [side_erase] at hf
        rw [inner_down] at hv
        obtain ⟨hv',h0,h1⟩ := hm b hf hv
        have hb : v ∈ block p l q r b := List.mem_append_right _ hv'
        exact ⟨(hin b hb).2,h0,no b hb h1⟩
    · intro e he f hf v hv hw
      rcases edge_cases he with ⟨b,rfl⟩|⟨b,e',he',rfl⟩ <;>
        rcases edge_cases hf with ⟨c,rfl⟩|⟨c,f',hf',rfl⟩ <;>
        simp only [d,inner_stem,inner_down,side_erase] at *
      · obtain rfl := h.split (b := b) (c := c) (List.mem_append_left _ hv) (List.mem_append_left _ hw)
        rfl
      · have hm' := (hm c hf' hw).1
        obtain rfl := h.split (b := b) (c := c) (List.mem_append_left _ hv) (List.mem_append_right _ hm')
        exact ((h.good b).2.2 _ hv hm').elim
      · have hm' := (hm b he' hv).1
        obtain rfl := h.split (b := b) (c := c) (List.mem_append_right _ hm') (List.mem_append_left _ hw)
        exact ((h.good b).2.2 _ hw hm').elim
      · obtain rfl := h.split (b := b) (c := c)
          (List.mem_append_right _ (hm b he' hv).1) (List.mem_append_right _ (hm c hf' hw).1)
        rw [(z b).unique _ he' _ hf' v (by rwa [(hz b).2]) (by rwa [(hz b).2])]
    · intro a
      have hi (b : Bool) : a ∈ (side l r b).arcs ↔
          ∃ e ∈ treeArcs (side l r b).erase, a ∈ line ((side l r b).center e.1)
            ((side l r b).inner e ++ [(side l r b).center e.2]) := by
        rw [(z b).arcs,(hz b).1,(hz b).2]
      rw [in_arcs_iff,erase]
      constructor
      · rintro ⟨b,hb|hb⟩
        · refine ⟨_,stem_mem _ _ b,?_⟩
          rw [inner_stem]
          change a ∈ line x (side p q b ++ [d.center (b :: [])])
          rwa [center_branch,center_root]
        · obtain ⟨e,he,ha⟩ := (hi b).mp hb
          refine ⟨down b e,down_mem.mpr (by rwa [side_erase]),?_⟩
          rw [inner_down]
          simpa only [d,down,center_branch] using ha
      · rintro ⟨e,he,ha⟩
        rcases edge_cases he with ⟨b,rfl⟩|⟨b,f,hf,rfl⟩
        · refine ⟨b,Or.inl ?_⟩
          rw [inner_stem] at ha
          change a ∈ line x (side p q b ++ [d.center (b :: [])]) at ha
          rwa [center_branch,center_root] at ha
        · rw [inner_down] at ha
          exact ⟨b,Or.inr ((hi b).mpr ⟨f, by rwa [←side_erase],
            by simpa only [d,down,center_branch] using ha⟩)⟩
    · intro v hv
      rcases in_join_iff.mp (List.mem_toFinset.mp hv) with rfl|⟨b,hb⟩
      · exact Or.inl ⟨[],addresses_root _,rfl⟩
      rw [erase]
      rcases List.mem_append.mp hb with hb|hb
      · exact Or.inr ⟨_,stem_mem _ _ b,by rwa [inner_stem]⟩
      rcases (z b).cover v (List.mem_toFinset.mpr hb) with ⟨u,hu,hv⟩|⟨e,he,hv⟩
      · rw [(hz b).1] at hv
        exact Or.inl ⟨b::u, by rwa [addresses_branch,side_erase],by rwa [center_branch]⟩
      · rw [(hz b).2] at hv
        exact Or.inr ⟨down b e,down_mem.mpr (by rwa [side_erase]),by rwa [inner_down]⟩

end Draw

end
end FixedTreeParsimony
