module

public import FixedTreeParsimony.Lower
public import FixedTreeParsimony.Temporal

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Cut

def spine := mark 2
def forkPt := mark 3
def hub (i : ℕ) (b : Bool) := mark 4 (pos i b)
def hinge (i : ℕ) (b : Bool) := mark 5 (pos i b)
def point (f : Site) (i : ℕ) (b : Bool) := if b = f i then recv i else donor i

def branch (f : Site) (i : ℕ) (b : Bool) :=
  Draw.join (hub i b) []
    (.join (hinge i b) [point f i b] (.tip (tax i b 0)) [] (.tip (tax i b 1)))
    [] (.tip (tax i b 2))

def pairDraw (f : Site) (i : ℕ) :=
  Draw.join (forkPt i) [] (branch f i false) [] (branch f i true)

def drawing (f : Site) : ℕ → Draw
  | 0 => .tip 0
  | i+1 => .join (spine i) [] (pairDraw f i) [] (drawing f i)

def witness (n : ℕ) (f : Site) := network (drawing f n) (range n)

variable {n i : ℕ} {f : Site} {v : Vertex}

theorem drawing_base (f : Site) (n : ℕ) : (drawing f n).erase = base n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Tree.fork (pair n)) ih

theorem drawing_clean (f : Site) (n : ℕ) : (drawing f n).clean := by
  induction n with
  | zero => trivial
  | succ n ih =>
    cases he : f n <;>
      simp [drawing,pairDraw,branch,Draw.clean,point,donor,recv,spine,forkPt,hub,hinge,he,ih]

def group (f : Site) (n : ℕ) := spine n :: (pairDraw f n).nodes

def level (i : ℕ) (v : Vertex) : Prop :=
  (∃ x, v = .inr x ∧ 6*i < x ∧ x ≤ 6*i + 6) ∨
  (∃ k, v = mark k i ∧ k < 4) ∨
  (∃ k j, v = mark k j ∧ 4 ≤ k ∧ 2*i ≤ j ∧ j < 2*i+2)

theorem row_level (h : v ∈ group f i) : level i v := by
  have h0 (x) (hx : 6*i < x ∧ x ≤ 6*i+6) : level i (.inr x) :=
    Or.inl ⟨_,rfl,hx⟩
  have h1 (k) (hk : k < 4) : level i (mark k i) :=
    Or.inr (Or.inl ⟨_,rfl,hk⟩)
  have h2 (k j) (hk : 4 ≤ k) (hj : 2*i ≤ j ∧ j < 2*i+2) : level i (mark k j) :=
    Or.inr (Or.inr ⟨_,_,rfl,hk,hj⟩)
  simp only [group,pairDraw,branch,Draw.nodes,List.nil_append,List.cons_append,
    List.mem_cons] at h
  cases he : f i <;>
    simp [point,he,spine,forkPt,hub,hinge,recv,donor,tax,pos] at h <;>
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact h0 _ (by omega) | exact h1 _ (by decide) | exact h2 _ _ (by decide) (by omega)

theorem level_unique {i j} (h : level i v) (h' : level j v) : i = j := by
  rcases h with ⟨x,rfl,h⟩|⟨k,rfl,h⟩|⟨k,x,rfl,h⟩ <;>
    rcases h' with ⟨y,he,h'⟩|⟨m,he,h'⟩|⟨m,y,he,h'⟩ <;>
    simp only [mark_tip,tip_mark,Sum.inr.injEq,mark_eq] at he <;> omega

theorem group_free (f : Site) (i : ℕ) : (group f i).Nodup := by
  cases he : f i <;> simp [group,pairDraw,branch,Draw.nodes,List.nodup_cons,he,
    spine,forkPt,hub,hinge,point,recv,donor,tax,pos] <;> omega

theorem drawing_nodes (f : Site) (n : ℕ) :
    (drawing f (n+1)).nodes = group f n ++ (drawing f n).nodes := by
  simp [drawing,Draw.nodes,group]

theorem drawing_bound (h : v ∈ (drawing f n).nodes) :
    v = .inr 0 ∨ ∃ i < n, level i v := by
  induction n with
  | zero => simp [drawing,Draw.nodes] at h; exact Or.inl h
  | succ n ih =>
    rw [drawing_nodes] at h
    rcases List.mem_append.mp h with h|h
    · exact Or.inr ⟨_,Nat.lt_succ_self _,row_level h⟩
    rcases ih h with h|⟨i,hi,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,by omega,h⟩

theorem drawing_free (f : Site) (n : ℕ) : (drawing f n).nodes.Nodup := by
  induction n with
  | zero => simp [drawing,Draw.nodes]
  | succ n ih =>
    rw [drawing_nodes,List.nodup_append]
    refine ⟨group_free _ _, ih,?_⟩
    intro v hv u hu eq
    subst u
    have h := row_level hv
    rcases drawing_bound hu with rfl|⟨j,hj,h'⟩
    · simp [level] at h
    · exact (Nat.ne_of_lt hj) (level_unique h' h)

theorem joint_endpoints (f : Site) (i : ℕ) :
    donor i ∈ (pairDraw f i).mids ∧ recv i ∈ (pairDraw f i).mids := by
  cases he : f i <;> simp [pairDraw,branch,Draw.mids,point,he]

theorem drawing_endpoints (f : Site) (n : ℕ) (i) (hi : i ∈ range n) :
    donor i ∈ (drawing f n).mids ∧ recv i ∈ (drawing f n).mids := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    simp only [drawing,Draw.mids,List.nil_append,List.mem_append]
    rw [mem_range] at hi
    by_cases he : i = n
    · subst i
      exact ⟨Or.inl (joint_endpoints _ _).1,Or.inl (joint_endpoints _ _).2⟩
    obtain ⟨h1,h2⟩ := ih (mem_range.mpr (by omega))
    exact ⟨Or.inr h1,Or.inr h2⟩

theorem pos_ix (i : ℕ) (b : Bool) :
    pos i b / 2 = i ∧ decide (pos i b % 2 = 1) = b := by
  cases b <;> simp [pos]; omega

abbrev Vals (α : Type) := ℕ → Bool → α
theorem name_values {α : Type} (a b c d : ℕ → α) (h z : Vals α) (L : ℕ → α) :
    ∃ τ : Vertex → α, (∀ i, τ (donor i) = a i) ∧ (∀ i, τ (recv i) = b i) ∧
    (∀ i, τ (spine i) = c i) ∧ (∀ i, τ (forkPt i) = d i) ∧
    (∀ i p, τ (hub i p) = h i p) ∧ (∀ i p, τ (hinge i p) = z i p) ∧
    ∀ i, τ (.inr i) = L i := by
  obtain ⟨τ,h1,h2⟩ := decorate (fun k j =>
    if k = 0 then a j else if k = 1 then b j else if k = 2 then c j else if k = 3 then d j
    else if k = 4 then h (j / 2) (decide (j % 2 = 1)) else z (j / 2) (decide (j % 2 = 1))) L
  refine ⟨τ,?_,?_,?_,?_,?_,?_,h2⟩ <;>
    simp [donor,recv,spine,forkPt,hub,hinge,h1,(pos_ix _ _).1,(pos_ix _ _).2]

structure Times (f : Site) (n t : ℕ) (τ : Vertex → ℕ) : Prop where
  dnr : ∀ i, τ (donor i) = n+4
  recp : ∀ i, τ (recv i) = n+4
  common : ∀ i, τ (spine i) = n-i
  split : ∀ i, τ (forkPt i) = n+1
  branch : ∀ i b, τ (hub i b) = n+2
  fork : ∀ i b, τ (hinge i b) = n+3 + if b = f i then t else 0
  tip : ∀ x, τ (.inr x) = n+5

theorem clock (f : Site) (n t : ℕ) : ∃ τ, Times f n t τ := by
  obtain ⟨τ,h1,h2,h3,h4,h5,h6,h7⟩ := name_values
    (fun _ => n+4) (fun _ => n+4) (fun i => n-i) (fun _ => n+1)
    (fun _ _ => n+2) (fun i b => n+3 + if b = f i then t else 0) (fun _ => n+5)
  exact ⟨τ,h1,h2,h3,h4,h5,h6,h7⟩

def obeys (n t : ℕ) (τ : Vertex → ℕ) (e : Arc) :=
  if t = 1 ∧ ∃ i ∈ range n, e.2 = recv i then τ e.1 = τ e.2 else τ e.1 < τ e.2

variable {t : ℕ} {τ : Vertex → ℕ} {e : Arc} {b : Bool}

theorem branch_clock (ht : Times f n t τ) (hj : t ≤ 1) (hi : i < n)
    (he : e ∈ (branch f i b).arcs) : obeys n t τ e := by
  simp only [branch,Draw.arcs,Draw.top,List.nil_append,List.cons_append,line_cons,line_nil,
    mem_union,mem_insert,notMem_empty,or_false] at he
  rcases he with ((rfl|((rfl|rfl)|rfl))|rfl)
  · simp only [obeys,ht.branch,ht.fork]
    simp [recv,hinge]
    split <;> omega
  · simp only [obeys,ht.fork,point]
    by_cases hx : b = f i
    · simp only [hx,↓reduceIte,ht.recp]
      rw [if_congr (show (t = 1 ∧ ∃ j ∈ range n, recv i = recv j) ↔ t = 1 from
        ⟨And.left,fun h => ⟨h,_,mem_range.mpr hi,rfl⟩⟩) rfl rfl]
      split <;> omega
    · simp only [hx,↓reduceIte,ht.dnr]
      simp [donor,recv]
  · simp only [obeys,point,ht.tip]
    simp only [show ¬(t = 1 ∧ ∃ j ∈ range n, Sum.inr (tax i b 0) = recv j) by simp [recv],↓reduceIte]
    split <;> simp [ht.dnr,ht.recp]
  · simp only [obeys,ht.fork,ht.tip]
    simp [recv]
    split <;> omega
  · simp only [obeys,ht.branch,ht.tip]
    simp [recv]

theorem all_clocks (ht : Times f n t τ) (hj : t ≤ 1)
    (h : i ≤ n) (he : e ∈ (drawing f i).arcs) : obeys n t τ e := by
  induction i with
  | zero => simp [drawing,Draw.arcs] at he
  | succ i ih =>
    simp only [drawing,pairDraw,Draw.arcs,Draw.top,List.nil_append,line_cons,line_nil,
      mem_insert,mem_union,notMem_empty,or_false] at he
    rcases he with ((rfl|((rfl|h')|(rfl|h')))|(rfl|h'))
    · simp only [obeys,ht.common,ht.split]
      simp [forkPt,recv]
      omega
    · change obeys n t τ (forkPt i, hub i false)
      simp only [obeys,ht.split,ht.branch]
      simp [hub,recv]
    · exact branch_clock ht hj h h'
    · change obeys n t τ (forkPt i, hub i true)
      simp only [obeys,ht.split,ht.branch]
      simp [hub,recv]
    · exact branch_clock ht hj h h'
    · cases i <;> simp only [drawing,obeys,ht.common,ht.tip] <;> simp [spine,recv]; omega
    · exact ih (by omega) h'

theorem legal (f : Site) (n : ℕ) : (witness n f).valid (base n) n := by
  obtain ⟨τ,hτ⟩ := clock f n 0
  obtain ⟨γ,hγ⟩ := clock f n 1
  rw [←drawing_base f n]
  apply network_valid (drawing_free f n) (drawing_clean f n) (card_range n).le
    (drawing_endpoints f n) τ γ
  · intro e he
    have h1 := all_clocks hτ (by decide) le_rfl he
    have h2 := all_clocks hγ (by decide) le_rfl he
    simp only [obeys,zero_ne_one,false_and,true_and,↓reduceIte] at h1 h2
    exact ⟨h1,h2⟩
  · intro i _
    rw [hτ.dnr,hτ.recp,hγ.dnr,hγ.recp]
    exact ⟨rfl,rfl⟩

end Cut

end
end FixedTreeParsimony
