module

public import HybridBudget.Defs

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}

abbrev Path (E : V → V → Prop) := ReflTransGen E
abbrev Free (E : V → V → Prop) := ∀ v, ¬ TransGen E v v
abbrev Part (E F : V → V → Prop) := ∀ ⦃u v⦄, E u v → F u v

def One (P : V → Prop) : Prop := ∀ ⦃u v⦄, P u → P v → u = v
def Two (P : V → Prop) : Prop := ∀ ⦃u v w⦄, P u → P v → P w → u ≠ v → w = u ∨ w = v

def Inp (E : V → V → Prop) (v : V) (u : V) : Prop := E u v
def Join (E : V → V → Prop) (v : V) : Prop := ¬ One (Inp E v)
def Side (E : V → V → Prop) (u v : V) : Prop := E u v ∨ E v u
def Skip (E : V → V → Prop) (a b u v : V) : Prop :=
  Side E u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
def Ring (E : V → V → Prop) (u v : V) : Prop :=
  Side E u v ∧ Path (Skip E u v) u v

noncomputable def region [Fintype V] (P : V → Prop) : Finset V := by
  classical
  exact univ.filter P

noncomputable def joins [Fintype V] (E : V → V → Prop) : Finset V := region (Join E)

noncomputable def mass [Fintype V] (E : V → V → Prop) : ℕ := (joins E).card

def Cap [Fintype V] (E : V → V → Prop) (k : ℕ) : Prop :=
  ∀ u, (region fun v => Join E v ∧ Path (Ring E) u v).card ≤ k

structure Frame (E : V → V → Prop) (ρ : V) : Prop where
  dag : Free E
  start : ∀ ⦃u v⦄, E u v → Path E ρ u
  pin : ∀ v, Two (Inp E v)
  pout : ∀ v, Two (E v)
  thin : ∀ ⦃v⦄, Join E v → One (E v)

structure Real (E : V → V → Prop) (ρ : V) (L : ℕ → V) (X : Finset ℕ) :
    Prop extends Frame E ρ where
  route : ∀ ⦃i⦄, i ∈ X → Path E ρ (L i)
  leaf : ∀ ⦃i v⦄, i ∈ X → ¬ E (L i) v
  tip : ∀ ⦃i⦄, i ∈ X → One (Inp E (L i))
  inj : ∀ ⦃i j⦄, i ∈ X → j ∈ X → L i = L j → i = j

structure Sel (E R : V → V → Prop) : Prop where
  sub : Part R E
  enter : ∀ ⦃u v⦄, E u v → ∃ p, R p v
  one : ∀ ⦃u v w⦄, R u v → R w v → u = w

def Close (R : V → V → Prop) (a b c : V) : Prop :=
  ∃ u, Path R u a ∧ Path R u b ∧ ¬ Path R u c

def Seen (E : V → V → Prop) (L : ℕ → V) (t : Triplet) : Prop :=
  ∃ R, Sel E R ∧ Close R (L t.left) (L t.right) (L t.out)

def Meets (E : V → V → Prop) (L : ℕ → V) (T : Table) : Prop :=
  ∀ t ∈ T, Seen E L t

@[simp] lemma mem_region [Fintype V] {P : V → Prop} : v ∈ region P ↔ P v := by
  classical
  simp [region]

@[simp] lemma mem_joins [Fintype V] : v ∈ joins E ↔ Join E v := mem_region

lemma one_iff [Fintype V] {P : V → Prop} : One P ↔ (region P).card ≤ 1 := by
  simp only [One,card_le_one_iff,mem_region]

lemma fail_one {P : V → Prop} (h : ¬ One P) : ∃ u v, P u ∧ P v ∧ u ≠ v := by
  by_contra! no
  exact h (fun _ _ p q => no _ _ p q)

lemma two_of_card [Fintype V] {P : V → Prop} (h : (region P).card ≤ 2) : Two P := by
  classical
  intro u v w pu pv pw ne
  have h1 : ({u,v} : Finset V) ⊆ region P := by simp [insert_subset_iff,pu,pv]
  have hc : (region P).card ≤ ({u,v} : Finset V).card := by simpa [ne] using h
  have hh := mem_region.mpr pw
  rw [← eq_of_subset_of_card_le h1 hc] at hh
  simpa using hh

lemma card_of_two [Fintype V] {P : V → Prop} (h : Two P) (ne : ¬ One P) :
    (region P).card = 2 := by
  classical
  obtain ⟨u,v,p,q,d⟩ := fail_one ne
  have eq : region P = {u,v} := by
    ext w
    simp only [mem_region,mem_insert,mem_singleton]
    exact ⟨fun t => h p q t d,by rintro (rfl|rfl) <;> assumption⟩
  simp [eq,d]

lemma singleton_count [Fintype V] {P : V → Prop} (h : One P) (p : P v) :
    (region P).card = 1 := by
  have lo := card_pos.mpr (show (region P).Nonempty from ⟨v,mem_region.mpr p⟩)
  exact le_antisymm (one_iff.mp h) lo

lemma One.sub {P Q : V → Prop} (h : One Q) (sub : ∀ ⦃i⦄, P i → Q i) : One P :=
  fun _ _ p q => h (sub p) (sub q)

lemma Two.sub {P Q : V → Prop} (h : Two Q) (sub : ∀ ⦃i⦄, P i → Q i) : Two P :=
  fun _ _ _ p q r => h (sub p) (sub q) (sub r)

lemma join_sub (f : Part E F) (h : Join E v) : Join F v :=
  fun e => h (e.sub fun _ p => f p)

lemma mass_sub [Fintype V] (f : Part E F) : mass E ≤ mass F :=
  card_le_card (fun _ h => mem_joins.mpr (join_sub f (mem_joins.mp h)))

lemma Cap.mono [Fintype V] (h : Cap E k) (t : k ≤ r) : Cap E r :=
  fun u => (h u).trans t

lemma cap_of_mass [Fintype V] (h : mass E ≤ k) : Cap E k := by
  intro u
  refine le_trans (card_le_card (t:=joins E) fun v hv => ?_) h
  exact mem_joins.mpr (mem_region.mp hv).1

lemma path_map {W : Type} {D : W → W → Prop} {f : V → W}
    (h : ∀ ⦃u v⦄, E u v → Path D (f u) (f v)) (p : Path E x y) : Path D (f x) (f y) := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (h e)

lemma path_sub (h : Part E F) (p : Path E a b) : Path F a b :=
  path_map (f:=id) (fun _ _ e => .single (h e)) p

lemma path_flip (h : ∀ ⦃u v⦄, E u v → F v u) (p : Path E x y) : Path F y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .head (h e) ih

lemma dag_edge (d : Free E) (e : E x y) (p : Path E y x) : False :=
  d x (TransGen.trans_left (.single e) p)

lemma dag_ne (d : Free E) (e : E x y) : x ≠ y := by
  rintro rfl
  exact dag_edge d e .refl

lemma dag_anti (d : Free E) (p : Path E a b) (q : Path E b a) : a = b := by
  rcases p.cases_head with h|⟨x,e,r⟩
  · exact h
  exact (dag_edge d e (r.trans q)).elim

lemma no_root (g : Frame E ρ) (e : E u ρ) : False := dag_edge g.dag e (g.start e)

lemma skip_flip (e : Skip E a b x y) : Skip E a b y x :=
  ⟨e.1.symm,by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩); exact e.2 (.inr ⟨rfl,rfl⟩); exact e.2 (.inl ⟨rfl,rfl⟩)⟩

lemma skip_swap (e : Skip E a b x y) : Skip E b a x y := ⟨e.1,fun h => e.2 h.symm⟩

lemma ring_flip (h : Ring E x y) : Ring E y x :=
  ⟨h.1.symm,path_flip (fun _ _ e => skip_swap (skip_flip e)) h.2⟩

lemma ring_sub (f : Part E F) (h : Ring E x y) : Ring F x y := by
  have s : Part (Side E) (Side F) := fun _ _ e => e.imp (fun p => f p) (fun p => f p)
  exact ⟨s h.1,path_sub (fun _ _ e => ⟨s e.1,e.2⟩) h.2⟩

lemma Cap.sub [Fintype V] (h : Cap F k) (f : Part E F) : Cap E k := by
  intro u
  refine le_trans (card_le_card fun v hv => ?_) (h u)
  obtain ⟨j,p⟩ := mem_region.mp hv
  exact mem_region.mpr ⟨join_sub f j,path_sub (fun _ _ e => ring_sub f e) p⟩

lemma exists_sel (E : V → V → Prop) : ∃ S, Sel E S := by
  classical
  let S (u v : V) := ∃ e : ∃ a, E a v, u = Classical.choose e
  refine ⟨S,?_,?_,?_⟩
  · rintro u v ⟨e,rfl⟩
    exact Classical.choose_spec e
  · intro u v h
    exact ⟨_,⟨u,h⟩,rfl⟩
  rintro u v w ⟨e,rfl⟩ ⟨f,rfl⟩
  rfl

lemma same_branch (s : Sel E S) (p : Path S u x) (q : Path S v x) :
    Path S u v ∨ Path S v u := by
  induction p with
  | refl => exact .inr q
  | @tail b c p e ih =>
    rcases q.cases_tail with rfl|⟨w,q,d⟩
    · exact .inl (.tail p e)
    rw [s.one d e] at q
    exact ih q

lemma conflict (s : Sel E S) (p : Close S a b c) (q : Close S a c b) : False := by
  obtain ⟨x,xa,xb,xc⟩ := p
  obtain ⟨y,ya,yc,yb⟩ := q
  exact (same_branch s xa ya).elim (fun r => xc (r.trans yc)) (fun r => yb (r.trans xb))

lemma Close.swap (p : Close S a b c) : Close S b a c := by
  obtain ⟨x,xa,xb,xc⟩ := p
  exact ⟨x,xb,xa,xc⟩

lemma Seen.swap (h : Seen E L t) : Seen E L t.swap := by
  obtain ⟨s,hs,p⟩ := h
  exact ⟨s,hs,p.swap⟩

lemma Meets.demand (h : Meets E L T) (d : Demands T t) : Seen E L t :=
  d.elim (h t) (fun e => (h t.swap e).swap)

noncomputable def depth [Fintype V] (E : V → V → Prop) (v : V) :=
  (region fun u => Path E u v).card

lemma depth_inc [Fintype V] (d : Free E) (e : E u v) : depth E u < depth E v := by
  refine card_lt_card ⟨fun _ p => mem_region.mpr ((mem_region.mp p).tail e),?_⟩
  intro eq
  have p := mem_region.mp (eq (mem_region.mpr (.refl : Path E v v)))
  exact dag_edge d e p

lemma depth_le [Fintype V] (d : Free E) (p : Path E u v) : depth E u ≤ depth E v := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (depth_inc d e).le

lemma rooted [Fintype V] (g : Frame E ρ) (f : Part F E)
    (h : ∀ ⦃x y⦄, E x y → ∃ a, F a y) (p : Path E ρ v) : Path F ρ v := by
  induction eq : depth E v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    rcases p.cases_tail with e|⟨u,_,e⟩
    · rw [e]
    obtain ⟨a,t⟩ := h e
    have t' := f t
    exact .tail (ih _ (eq ▸ depth_inc g.dag t') (g.start t') rfl) t

lemma Sel.rooted [Fintype V] (s : Sel E S) (g : Frame E ρ) (p : Path E ρ v) :
    Path S ρ v := HybridBudget.rooted g s.sub s.enter p

end HybridBudget
