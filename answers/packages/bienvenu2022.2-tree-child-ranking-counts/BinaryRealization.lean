module
public import Mathlib.Tactic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public noncomputable section
namespace BinaryRealization

attribute [local instance] Classical.propDecidable
variable {A : Type*} [Fintype A] {D : A → A → Prop}

abbrev Pred (D : A → A → Prop) (a : A) := {b // D b a}
abbrev Succ (D : A → A → Prop) (a : A) := {b // D a b}
abbrev Edge (D : A → A → Prop) := {p : A × A // D p.1 p.2}
abbrev Join (D : A → A → Prop) := {a // Fintype.card (Pred D a) = 2}

structure Diagram (D : A → A → Prop) where
  root : A
  height : A → ℕ
  rises : ∀ {a b}, D a b → height a < height b
  root_free : ∀ a, ¬D a root
  has_parent : ∀ a, a ≠ root → Nonempty (Pred D a)
  in_bound : ∀ a, Fintype.card (Pred D a) ≤ 2
  out_bound : ∀ a, Fintype.card (Succ D a) ≤ 2

variable (G : Diagram D)
abbrev Slot := Fin 2

def outlet (a : A) : Succ D a ↪ Slot :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using G.out_bound a))

def inlet (b : Join D) : Pred D b.val ≃ Slot := Fintype.equivFinOfCardEq b.property

def edgeIn (b : A) (u : Pred D b) : Edge D := ⟨(u.val,b),u.property⟩
def edgeOut (a : A) (w : Succ D a) : Edge D := ⟨(a,w.val),w.property⟩

inductive Core (E J : Type*) where
  | root
  | head (e : E)
  | hybrid (j : J)
  deriving Fintype, DecidableEq

abbrev C (D : A → A → Prop) := Core (Edge D) (Join D)
def event : C D → A
  | .root => G.root
  | .head e => e.val.2
  | .hybrid b => b.val

def source (a : A) (i : Slot) : C D :=
  if h : a=G.root then .root
  else if hj : Fintype.card (Pred D a)=2 then
    .head (edgeIn a ((inlet (D:=D) ⟨a,hj⟩).symm i))
  else .head (edgeIn a (Classical.choice (G.has_parent a h)))

@[simp] theorem owner_source (a : A) (i : Slot) : event G (source G a i) = a := by
  unfold source
  split_ifs <;> simp_all [event,edgeIn]

theorem no_join_root : Fintype.card (Pred D G.root) ≠ 2 := by
  have : IsEmpty (Pred D G.root) := ⟨fun p => G.root_free p.val p.property⟩
  simp

theorem join_ne_root (b : Join D) : b.val ≠ G.root := by
  intro eq
  exact no_join_root G (eq ▸ b.property)

theorem source_join (b : Join D) (i : Slot) :
    source G b.val i = .head (edgeIn b.val ((inlet b).symm i)) := by
  simp [source,join_ne_root G b,b.property]

include G in
theorem sole_parent (a : A) (h : Fintype.card (Pred D a) ≠ 2) (x y : Pred D a) : x=y := by
  have le := G.in_bound a
  have nonempty : Nonempty (Pred D a) := ⟨x⟩
  have pos := Fintype.card_pos_iff.mpr nonempty
  obtain ⟨z,hz⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card (Pred D a)=1 by omega)
  exact (hz x).trans (hz y).symm

theorem source_single {a : A} (h : Fintype.card (Pred D a) ≠ 2) (x : Pred D a) (i : Slot) :
    source G a i = .head (edgeIn a x) := by
  have ne : a ≠ G.root := fun eq => G.root_free x.val (eq ▸ x.property)
  simp only [source,dite_eq_right ne,dite_eq_right h]
  exact congrArg (fun p => Core.head (edgeIn a p)) (sole_parent G a h _ x)

theorem source_root (i : Slot) : source G G.root i = .root := by simp [source]

def used (p : A × Slot) := ∃ w : Succ D p.1, outlet G p.1 w = p.2
abbrev Tips := {p : A × Slot // ¬ used G p} ⊕ Join D
abbrev V := C D ⊕ Tips G

def target (a : A) (i : Slot) : V G :=
  if h : used G (a,i) then .inl (.head (edgeOut a h.choose))
  else .inr (.inl ⟨(a,i),h⟩)

theorem target_used (a : A) (w : Succ D a) :
    target G a (outlet G a w) = .inl (.head (edgeOut a w)) := by
  have h : used G (a,outlet G a w) := ⟨w,rfl⟩
  rw [target,dite_eq_left h]
  rw [(outlet G a).injective h.choose_spec]

theorem target_free (p : {p : A × Slot // ¬used G p}) :
    target G p.val.1 p.val.2 = .inr (.inl p) := by rw [target,dite_eq_right p.property]

theorem target_injective : Function.Injective (fun p : A × Slot => target G p.1 p.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  dsimp only at eq
  unfold target at eq
  split_ifs at eq with h k k
  · have ee : (a,(h.choose).val) = (b,k.choose.val) := by simpa [edgeOut,Subtype.ext_iff] using eq
    cases Prod.mk.inj ee with
    | intro ab uv =>
      subst b
      have same : h.choose = k.choose := Subtype.ext uv
      have hi := h.choose_spec; have hj := k.choose_spec
      dsimp at hi hj
      exact congrArg (Prod.mk a) (hi.symm.trans ((congrArg (outlet G a) same).trans hj))
  · cases eq; rfl

inductive Arc : V G → V G → Prop where
  | emit (a : A) (i : Slot) : Arc (.inl (source G a i)) (target G a i)
  | merge (b : Join D) (p : Pred D b.val) : Arc (.inl (.head (edgeIn b.val p))) (.inl (.hybrid b))
  | tip (b : Join D) : Arc (.inl (.hybrid b)) (.inr (.inr b))

theorem edge_arc (a : A) (w : Succ D a) :
    Arc G (.inl (source G a (outlet G a w))) (.inl (.head (edgeOut a w))) :=
  target_used G a w ▸ Arc.emit a (outlet G a w)

def retArc (u v : C D) := Arc G (.inl u) (.inl v) ∧ ∃ j, v=.hybrid j

def repr (a : A) : C D := if h : Fintype.card (Pred D a)=2 then .hybrid ⟨a,h⟩ else source G a 0

@[simp] theorem owner_repr (a : A) : event G (repr G a)=a := by
  unfold repr; split_ifs
  · rfl
  · exact owner_source G _ _

theorem target_cases (a : A) (i : Slot) :
    (∃ w : Succ D a, outlet G a w=i ∧ target G a i=.inl (.head (edgeOut a w))) ∨
    (∃ p : {p : A×Slot // ¬used G p}, p.val=(a,i) ∧ target G a i=.inr (.inl p)) := by
  by_cases h : used G (a,i)
  · obtain ⟨w,hw⟩ := h
    change outlet G a w=i at hw
    exact Or.inl ⟨w,hw,hw ▸ target_used G a w⟩
  · exact Or.inr ⟨⟨_,h⟩,rfl,target_free G ⟨_,h⟩⟩

theorem merge_iff (u : V G) (b : Join D) :
    Arc G u (.inl (.hybrid b)) ↔ ∃ p : Pred D b.val, u=.inl (.head (edgeIn b.val p)) := by
  constructor
  · intro h
    generalize eq : (Sum.inl (Core.hybrid b) : V G) = v at h
    cases h with
    | emit a i => rcases target_cases G a i with ⟨_,_,ht⟩|⟨_,_,ht⟩ <;> simp_all
    | merge j p => cases Core.hybrid.inj (Sum.inl.inj eq); exact ⟨p,rfl⟩
    | tip j => simp_all
  · rintro ⟨p,rfl⟩; exact .merge _ _

theorem event_fibre (u v : C D) :
    Relation.EqvGen (retArc G) u v ↔ event G u=event G v := by
  have link (c : C D) : Relation.EqvGen (retArc G) c (repr G (event G c)) := by
    cases c with
    | root => rw [show event G .root=G.root from rfl,repr,dite_eq_right (no_join_root G),source_root]; exact .refl _
    | hybrid b => change Relation.EqvGen _ _ (repr G b.val); rw [repr,dite_eq_left b.property]; exact .refl _
    | head e =>
      rcases e with ⟨⟨a,b⟩,ab⟩
      change Relation.EqvGen _ _ (repr G b)
      by_cases h : Fintype.card (Pred D b)=2
      · rw [repr,dite_eq_left h]
        exact .rel _ _ ⟨Arc.merge ⟨b,h⟩ ⟨a,ab⟩,_,rfl⟩
      · rw [repr,dite_eq_right h,source_single G h ⟨a,ab⟩]; exact .refl _
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨arc,b,rfl⟩ := h
      obtain ⟨p,eq⟩ := (merge_iff G _ b).mp arc
      cases Sum.inl.inj eq; rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  · intro eq
    have l := link u; rw [eq] at l
    exact .trans _ _ _ l (.symm _ _ (link v))

def eventArc (a b : A) :=
  ∃ u v : C D, Arc G (.inl u) (.inl v) ∧ (∀ j,v ≠ .hybrid j) ∧ event G u=a ∧ event G v=b

theorem event_arc_iff (a b : A) : eventArc G a b ↔ D a b := by
  constructor
  · rintro ⟨u,v,arc,tree,rfl,rfl⟩
    generalize su : (Sum.inl u : V G) = s at arc
    generalize tv : (Sum.inl v : V G) = t at arc
    cases arc with
    | emit a i =>
      rcases target_cases G a i with ⟨w,_,ht⟩|⟨_,_,ht⟩
      · rw [ht] at tv; cases Sum.inl.inj su; cases Sum.inl.inj tv
        rw [owner_source]; exact w.property
      · simp_all
    | merge j p => cases Sum.inl.inj tv; exact (tree j rfl).elim
    | tip j => simp_all
  · intro ab
    exact ⟨_,_,edge_arc G a ⟨b,ab⟩,by simp,owner_source G _ _,rfl⟩


theorem rooted_events (a : A) : Relation.ReflTransGen D G.root a := by
  generalize ndef : G.height a = n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases h : a=G.root
    · subst a; exact .refl
    · obtain ⟨p⟩ := G.has_parent a h
      exact (ih (G.height p.val) (ndef ▸ G.rises p.property) _ rfl).tail p.property

abbrev Order (D : A → A → Prop) :=
  {p : A ≃ Fin (Fintype.card A) // ∀ a b, D a b → p a < p b}

structure VertexRanking where
  rank : C D → Fin (Fintype.card A)
  onto : Function.Surjective rank
  ties : ∀ u v, rank u = rank v ↔ Relation.EqvGen (retArc G) u v
  respects : ∀ u v, Arc G (.inl u) (.inl v) → (∀ j, v ≠ .hybrid j) → rank u < rank v

@[ext] theorem VertexRanking.ext {x y : VertexRanking G} (h : x.rank=y.rank) : x=y := by
  cases x; cases y; congr

def rankingOfOrder (p : Order D) : VertexRanking G where
  rank u := p.val (event G u)
  onto i := by obtain ⟨a,rfl⟩ := p.val.surjective i; exact ⟨repr G a,by simp⟩
  ties u v := by rw [Equiv.apply_eq_iff_eq,event_fibre]
  respects u v h tree := p.property _ _ ((event_arc_iff G _ _).mp ⟨u,v,h,tree,rfl,rfl⟩)

theorem rank_repr (p : VertexRanking G) (u : C D) : p.rank (repr G (event G u))=p.rank u :=
  (p.ties _ _).2 ((event_fibre G _ _).2 (owner_repr G _))

def orderOfRanking (p : VertexRanking G) : Order D := by
  let f := fun a => p.rank (repr G a)
  have bi : Function.Bijective f := ⟨by
    intro a b eq
    simpa using (event_fibre G _ _).1 ((p.ties _ _).1 eq),by
    intro i
    obtain ⟨u,rfl⟩ := p.onto i
    exact ⟨event G u,rank_repr G p u⟩⟩
  refine ⟨Equiv.ofBijective f bi,?_⟩
  rintro a b ab
  obtain ⟨u,v,h,tree,rfl,rfl⟩ := (event_arc_iff G a b).2 ab
  change p.rank (repr G (event G u)) < p.rank (repr G (event G v))
  rw [rank_repr,rank_repr]; exact p.respects _ _ h tree

def rankingEquiv : Order D ≃ VertexRanking G where
  toFun := rankingOfOrder G
  invFun := orderOfRanking G
  left_inv p := by apply Subtype.ext; apply Equiv.ext; intro a; exact congrArg p.val (owner_repr G a)
  right_inv p := by apply VertexRanking.ext; funext u; exact rank_repr G p u

theorem ranking_count : Nat.card (VertexRanking G)=Nat.card (Order D) :=
  (Nat.card_congr (rankingEquiv G)).symm

theorem root_rank (p : VertexRanking G) : (p.rank .root).val = 0 := by
  let e := (orderOfRanking G p).val
  have nonempty : Nonempty A := ⟨G.root⟩
  obtain ⟨a,ha⟩ := e.surjective ⟨0,Fintype.card_pos_iff.mpr nonempty⟩
  have le (x : A) (hx : Relation.ReflTransGen D G.root x) : e G.root ≤ e x := by
    induction hx with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans ((orderOfRanking G p).property _ _ h).le
  have bound := le a (rooted_events G a)
  rw [ha] at bound
  change (p.rank (repr G G.root)).val ≤ 0 at bound
  have eq : p.rank (repr G G.root)=p.rank .root := rank_repr G p .root
  rw [eq] at bound
  exact Nat.le_zero.mp bound

def coreHeight : C D → ℕ
  | .root => 2*G.height G.root
  | .head e => 2*G.height e.val.2
  | .hybrid b => 2*G.height b.val+1

def height : V G → ℕ
  | .inl c => coreHeight G c
  | .inr (.inl z) => 2*G.height z.val.1+2
  | .inr (.inr b) => 2*G.height b.val+2

theorem height_source (a : A) (i : Slot) : coreHeight G (source G a i)=2*G.height a := by
  unfold source; split_ifs <;> simp_all [coreHeight,edgeIn]

theorem arc_increases {u v : V G} (h : Arc G u v) : height G u < height G v := by
  cases h with
  | emit a i =>
    change coreHeight G (source G a i) < _
    rw [height_source]
    rcases target_cases G a i with ⟨w,_,ht⟩|⟨p,ep,ht⟩
    · rw [ht]; change 2*G.height a < 2*G.height w.val
      have := G.rises w.property; omega
    · rw [ht]; change 2*G.height a< 2*G.height p.val.1+2; rw [ep]; dsimp; omega
  | merge b p => change 2*G.height b.val<2*G.height b.val+1; omega
  | tip b => change 2*G.height b.val+1<2*G.height b.val+2; omega

theorem path_increases {u v : V G} (h : Relation.TransGen (Arc G) u v) : height G u < height G v := by
  induction h with
  | single h => exact arc_increases G h
  | tail _ h ih => exact ih.trans (arc_increases G h)

theorem arc_cases {u v : V G} (h : Arc G u v) :
    (∃ a i, u=.inl (source G a i) ∧ v=target G a i) ∨
    (∃ (b : Join D) (p : Pred D b.val), u=.inl (.head (edgeIn b.val p)) ∧ v=.inl (.hybrid b)) ∨
    (∃ b : Join D, u=.inl (.hybrid b) ∧ v=.inr (.inr b)) := by
  cases h with
  | emit a i => exact Or.inl ⟨a,i,rfl,rfl⟩
  | merge b p => exact Or.inr (Or.inl ⟨b,p,rfl,rfl⟩)
  | tip b => exact Or.inr (Or.inr ⟨b,rfl,rfl⟩)

theorem target_nonret (a : A) (i : Slot) (b : Join D) :
    target G a i ≠ .inl (.hybrid b) ∧ target G a i ≠ .inr (.inr b) :=
  by rcases target_cases G a i with ⟨_,_,ht⟩|⟨_,_,ht⟩ <;> simp [ht]

theorem source_nonret (a : A) (i : Slot) (b : Join D) : source G a i ≠ .hybrid b := by
  unfold source; split_ifs <;> simp

theorem parent_target (u : V G) (a : A) (i : Slot) :
    Arc G u (target G a i) ↔ u=.inl (source G a i) := by
  constructor
  · intro h
    rcases arc_cases G h with ⟨b,j,rfl,ht⟩|⟨b,_,_,ht⟩|⟨b,_,ht⟩
    · obtain eq : (a,i)=(b,j) := target_injective G ht
      cases eq; rfl
    · exact ((target_nonret G _ _ b).1 ht).elim
    · exact ((target_nonret G _ _ b).2 ht).elim
  · rintro rfl; exact .emit _ _

theorem parent_tip (u : V G) (b : Join D) : Arc G u (.inr (.inr b)) ↔ u=.inl (.hybrid b) := by
  constructor
  · intro h
    rcases arc_cases G h with ⟨a,i,_,ht⟩|⟨_,_,_,ht⟩|⟨j,rfl,ht⟩
    · exact ((target_nonret G _ _ b).2 ht.symm).elim
    · cases ht
    · cases ht; rfl
  · rintro rfl; exact .tip _

theorem root_indegree_zero (v : V G) : ¬ Arc G v (.inl .root) := by
  intro h
  rcases arc_cases G h with ⟨a,i,_,ht⟩|⟨_,_,_,ht⟩|⟨_,_,ht⟩
  · rcases target_cases G a i with ⟨_,_,e⟩|⟨_,_,e⟩ <;> simp_all
  · cases ht
  · cases ht

theorem parents_head (v : V G) (e : Edge D) :
    Arc G v (.inl (.head e)) ↔ v=.inl (source G e.val.1 (outlet G e.val.1 ⟨e.val.2,e.property⟩)) := by
  rcases e with ⟨⟨a,b⟩,ab⟩
  simpa only [target_used,edgeOut] using parent_target G v a (outlet G a ⟨b,ab⟩)

theorem parents_leaf (v : V G) (p : {p : A×Slot // ¬used G p}) :
    Arc G v (.inr (.inl p)) ↔ v=.inl (source G p.val.1 p.val.2) := by
  rw [←target_free G p,parent_target]

theorem equal_parents_height (u t v : V G) (uv : Arc G u v) (tv : Arc G t v) :
    height G u=height G t := by
  rcases v with (_|e|b)|(p|b)
  · exact (root_indegree_zero G _ uv).elim
  · rw [(parents_head G _ e).1 uv,(parents_head G _ e).1 tv]
  · obtain ⟨p,rfl⟩ := (merge_iff G _ b).1 uv
    obtain ⟨q,rfl⟩ := (merge_iff G _ b).1 tv
    rfl
  · rw [(parents_leaf G _ p).1 uv,(parents_leaf G _ p).1 tv]
  · rw [(parent_tip G _ b).1 uv,(parent_tip G _ b).1 tv]

/-- No arc has an alternative path of length at least two with the same endpoints. -/
theorem no_shortcut (u t v : V G) (uv : Arc G u v) (ut : Relation.TransGen (Arc G) u t) :
    ¬Arc G t v := fun tv => (path_increases G ut).ne (equal_parents_height G _ _ _ uv tv)

theorem out_fork (c : C D) (atSlot : ∀ i, source G (event G c) i = c)
    (single : Fintype.card (Pred D (event G c)) ≠ 2) (v : V G) :
    Arc G (.inl c) v ↔ ∃ i, v=target G (event G c) i := by
  constructor
  · intro h
    rcases arc_cases G h with ⟨a,i,eq,rfl⟩|⟨b,p,eq,_⟩|⟨b,eq,_⟩
    · have owner := congrArg (event G) (Sum.inl.inj eq)
      rw [owner_source] at owner
      exact ⟨i,by rw [owner]⟩
    · cases Sum.inl.inj eq; exact (single b.property).elim
    · exact ((source_nonret G _ 0 b) ((atSlot 0).trans (Sum.inl.inj eq))).elim
  · rintro ⟨i,rfl⟩
    have arc := Arc.emit (G:=G) (event G c) i
    rw [atSlot i] at arc
    exact arc

theorem gate_slot (b : Join D) (p : Pred D b.val) :
    source G b.val (inlet b p)=.head (edgeIn b.val p) := by
  rw [source_join,Equiv.symm_apply_apply]

theorem out_gate (b : Join D) (p : Pred D b.val) (v : V G) :
    Arc G (.inl (.head (edgeIn b.val p))) v ↔
      v=target G b.val (inlet b p) ∨ v=.inl (.hybrid b) := by
  constructor
  · intro h
    rcases arc_cases G h with ⟨a,i,eq,rfl⟩|⟨j,q,eq,rfl⟩|⟨j,eq,_⟩
    · have owner := congrArg (event G) (Sum.inl.inj eq)
      rw [owner_source] at owner
      change b.val=a at owner; subst a
      rw [source_join] at eq
      have same : p=(inlet b).symm i :=
        Subtype.ext (congrArg (fun x : Edge D => x.val.1) (Core.head.inj (Sum.inl.inj eq)))
      exact Or.inl (by rw [same,Equiv.apply_symm_apply])
    · have owner := congrArg (event G) (Sum.inl.inj eq)
      exact Or.inr (by rw [Subtype.ext (show b.val=j.val from owner)])
    · cases eq
  · rintro (rfl|rfl)
    · exact gate_slot G b p ▸ Arc.emit b.val (inlet b p)
    · exact .merge _ _

theorem out_hybrid (b : Join D) (v : V G) : Arc G (.inl (.hybrid b)) v ↔ v=.inr (.inr b) := by
  constructor
  · intro h
    rcases arc_cases G h with ⟨a,i,eq,_⟩|⟨_,_,eq,_⟩|⟨j,eq,rfl⟩
    · exact ((source_nonret G a i b) (Sum.inl.inj eq).symm).elim
    · cases eq
    · cases eq; rfl
  · rintro rfl; exact .tip _

theorem distinct_targets (a : A) : target G a 0 ≠ target G a 1 := by
  intro h
  have bad : (a,(0:Slot))=(a,(1:Slot)) := target_injective G h
  exact (by decide : (0:Slot)≠1) (Prod.mk.inj bad).2

def ExactlyTwo {B : Type*} (p : B → Prop) :=
  ∃ x y, x ≠ y ∧ ∀ z, p z ↔ z=x ∨ z=y

theorem ordinary_outputs (c : C D) (atSlot : ∀ i, source G (event G c) i=c)
    (single : Fintype.card (Pred D (event G c)) ≠ 2) : ExactlyTwo (Arc G (.inl c)) := by
  refine ⟨_,_,distinct_targets G (event G c),?_⟩
  intro v; rw [out_fork G c atSlot single]
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  · rintro (rfl|rfl); exact ⟨0,rfl⟩; exact ⟨1,rfl⟩

theorem binary_tree_vertices (c : C D) (nonhybrid : ∀ b, c ≠ .hybrid b) :
    ExactlyTwo (Arc G (.inl c)) := by
  cases c with
  | root => exact ordinary_outputs G .root (source_root G) (no_join_root G)
  | hybrid b => exact (nonhybrid b rfl).elim
  | head e =>
    rcases e with ⟨⟨a,b⟩,ab⟩
    by_cases hj : Fintype.card (Pred D b)=2
    · let j : Join D := ⟨b,hj⟩
      let p : Pred D b := ⟨a,ab⟩
      exact ⟨_,_,(target_nonret G _ _ j).1,out_gate G j p⟩
    · exact ordinary_outputs G _ (source_single G hj ⟨a,ab⟩) hj

theorem binary_hybrid_parents (b : Join D) : ExactlyTwo (fun u => Arc G u (.inl (.hybrid b))) := by
  let gate (i : Slot) : V G := .inl (.head (edgeIn b.val ((inlet b).symm i)))
  have inj : Function.Injective gate := by
    intro i j eq
    apply (inlet b).symm.injective
    apply Subtype.ext
    exact congrArg (fun e : Edge D => e.val.1) (Core.head.inj (Sum.inl.inj eq))
  refine ⟨gate 0,gate 1,fun h => (by decide : (0:Slot)≠1) (inj h),?_⟩
  intro v
  dsimp only
  rw [merge_iff]
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨i,rfl⟩ := (inlet b).symm.surjective p
    fin_cases i <;> simp [gate]
  · rintro (rfl|rfl) <;> exact ⟨_,rfl⟩

theorem leaves_terminal (p : Tips G) (v : V G) : ¬Arc G (.inr p) v := by
  intro h; rcases arc_cases G h with ⟨_,_,eq,_⟩|⟨_,_,eq,_⟩|⟨_,eq,_⟩ <;> cases eq

theorem has_outlet (c : C D) (ht : ∀ b,c≠.hybrid b) : ∃ a i, source G a i=c := by
  cases c with
  | root => exact ⟨_,0,source_root G _⟩
  | hybrid b => exact (ht b rfl).elim
  | head e =>
    rcases e with ⟨⟨a,b⟩,ab⟩
    by_cases hj : Fintype.card (Pred D b)=2
    · exact ⟨_,_,gate_slot G ⟨b,hj⟩ ⟨a,ab⟩⟩
    · exact ⟨_,0,source_single G hj ⟨a,ab⟩ _⟩

/-- Every internal vertex has a child with exactly one parent. -/
theorem tree_child (c : C D) :
    ∃ v : V G, Arc G (.inl c) v ∧ ∀ u, Arc G u v → u=.inl c := by
  by_cases h : ∃ b, c=.hybrid b
  · obtain ⟨b,rfl⟩ := h
    exact ⟨_,.tip b,fun u => (parent_tip G u b).1⟩
  · obtain ⟨a,i,rfl⟩ := has_outlet G c (fun b eq => h ⟨b,eq⟩)
    exact ⟨_,.emit a i,fun u => (parent_target G u a i).1⟩

theorem parent_exists (v : V G) (h : v ≠ .inl .root) : ∃ u, Arc G u v := by
  rcases v with (_|e|b)|(p|b)
  · exact (h rfl).elim
  · exact ⟨_,(parents_head G _ e).2 rfl⟩
  · exact ⟨_,.merge b ((inlet b).symm 0)⟩
  · exact ⟨_,(parents_leaf G _ p).2 rfl⟩
  · exact ⟨_,.tip b⟩

theorem rooted (v : V G) : Relation.ReflTransGen (Arc G) (.inl .root) v := by
  generalize ndef : height G v=n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases h : v=.inl .root
    · subst v; exact .refl
    · obtain ⟨u,arc⟩ := parent_exists G v h
      exact (ih (height G u) (ndef ▸ arc_increases G arc) _ rfl).tail arc


def usedEquiv : Edge D ≃ {p : A × Slot // used G p} where
  toFun e := ⟨(e.val.1,outlet G e.val.1 ⟨e.val.2,e.property⟩),_,rfl⟩
  invFun p := edgeOut p.val.1 p.property.choose
  left_inv e := by
    rcases e with ⟨⟨a,b⟩,ab⟩
    dsimp only
    let q : Succ D a := ⟨b,ab⟩
    let s : {p : A × Slot // used G p} := ⟨(a,outlet G a q),q,rfl⟩
    have eq : s.property.choose=q := (outlet G a).injective s.property.choose_spec
    exact Subtype.ext (congrArg (Prod.mk a) (congrArg Subtype.val eq))
  right_inv p := Subtype.ext (Prod.ext rfl p.property.choose_spec)

def edgeSigma : Edge D ≃ ((a : A) × Pred D a) where
  toFun e := ⟨e.val.2,⟨e.val.1,e.property⟩⟩
  invFun p := edgeIn p.1 p.2
  left_inv e := by rcases e with ⟨⟨a,b⟩,ab⟩; rfl
  right_inv p := by rcases p with ⟨a,⟨b,ba⟩⟩; rfl

include G in
theorem edge_count : Fintype.card (Edge D)+1=Fintype.card A+Fintype.card (Join D) := by
  have counts (a : A) : Fintype.card (Pred D a)+(if a=G.root then 1 else 0) =
      1+(if Fintype.card (Pred D a)=2 then 1 else 0) := by
    by_cases eq : a=G.root
    · subst a
      have : IsEmpty (Pred D G.root) := ⟨fun p => G.root_free p.val p.property⟩
      simp
    · have hp := Fintype.card_pos_iff.mpr (G.has_parent a eq)
      have hb := G.in_bound a
      split_ifs <;> omega
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => counts a)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at sum
  rw [Fintype.card_congr (edgeSigma (D:=D)),Fintype.card_sigma]
  simpa [Join,Fintype.card_subtype,Finset.sum_boole] using sum

theorem socket_count : Fintype.card (Edge D)+Fintype.card {p : A×Slot // ¬used G p} =
    2*Fintype.card A := by
  rw [Fintype.card_congr (usedEquiv G)]
  have h := Fintype.card_congr (Equiv.sumCompl (used G))
  simpa [Fintype.card_prod,Nat.mul_comm] using h

theorem leaf_count : Fintype.card (Tips G)=Fintype.card A+1 := by
  have h := socket_count G; have e := edge_count G
  rw [Fintype.card_sum]; omega

def coreEquiv : C D ≃ Option (Edge D ⊕ Join D) where
  toFun | .root => none | .head e => some (.inl e) | .hybrid j => some (.inr j)
  invFun | none => .root | some (.inl e) => .head e | some (.inr j) => .hybrid j
  left_inv := by rintro (_|_|_) <;> rfl
  right_inv := by rintro (_|(_|_)) <;> rfl

theorem vertex_count : Fintype.card (V G)=1+2*Fintype.card A+2*Fintype.card (Join D) := by
  have sc := socket_count G
  change Fintype.card (C D ⊕ Tips G)=_
  rw [Fintype.card_sum,Fintype.card_congr (coreEquiv (D:=D)),Fintype.card_option,Fintype.card_sum]
  change _+Fintype.card ({p : A×Slot // ¬used G p} ⊕ Join D)=_
  rw [Fintype.card_sum]
  omega

theorem size_bound : Fintype.card (V G)≤1+4*Fintype.card A := by
  rw [vertex_count]
  have := Fintype.card_subtype_le (fun a : A => Fintype.card (Pred D a)=2)
  change Fintype.card (Join D) ≤ Fintype.card A at this
  omega


/-- The direct relation used in Bienvenu--Lambert--Steel, Definition 1.3. -/
def immediateEvent (u v : C D) : Prop :=
  u=v ∨ retArc G u v ∨ retArc G v u ∨ ∃ w : V G, Arc G (.inl u) w ∧ Arc G (.inl v) w

theorem join_core (b : Join D) (c : C D) (owner : event G c=b.val) :
    c=.hybrid b ∨ ∃ p : Pred D b.val, c=.head (edgeIn b.val p) := by
  cases c with
  | root => exact ((join_ne_root G b) owner.symm).elim
  | hybrid j => exact Or.inl (congrArg Core.hybrid (Subtype.ext owner))
  | head e =>
    rcases e with ⟨⟨a,d⟩,ad⟩
    change d=b.val at owner; subst d
    exact Or.inr ⟨⟨a,ad⟩,rfl⟩

theorem single_core (c : C D) (single : Fintype.card (Pred D (event G c))≠2) :
    source G (event G c) 0=c := by
  cases c with
  | root => exact source_root G _
  | hybrid j => exact (single j.property).elim
  | head e => rcases e with ⟨⟨a,b⟩,ab⟩; exact source_single G single ⟨a,ab⟩ _

theorem immediate_event_iff (u v : C D) : immediateEvent G u v ↔ event G u=event G v := by
  constructor
  · rintro (rfl|h|h|⟨w,uw,vw⟩)
    · rfl
    · exact (event_fibre G _ _).1 (.rel _ _ h)
    · exact ((event_fibre G _ _).1 (.rel _ _ h)).symm
    · rcases w with (_|e|b)|(p|b)
      · exact (root_indegree_zero G _ uw).elim
      · exact congrArg (event G) (Sum.inl.inj (((parents_head G _ e).1 uw).trans ((parents_head G _ e).1 vw).symm))
      · obtain ⟨p,eq⟩ := (merge_iff G _ b).1 uw
        obtain ⟨q,fq⟩ := (merge_iff G _ b).1 vw
        rw [Sum.inl.inj eq,Sum.inl.inj fq]; rfl
      · exact congrArg (event G) (Sum.inl.inj (((parents_leaf G _ p).1 uw).trans ((parents_leaf G _ p).1 vw).symm))
      · exact congrArg (event G) (Sum.inl.inj (((parent_tip G _ b).1 uw).trans ((parent_tip G _ b).1 vw).symm))
  · intro eq
    by_cases h : Fintype.card (Pred D (event G v))=2
    · let b : Join D := ⟨event G v,h⟩
      rcases join_core G b u eq with x|⟨p,x⟩ <;> rcases join_core G b v rfl with y|⟨q,y⟩
      · exact Or.inl (x.trans y.symm)
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [x,y]; exact .merge _ _,b,x⟩))
      · exact Or.inr (Or.inl ⟨by rw [x,y]; exact .merge _ _,b,y⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨.inl (.hybrid b),by rw [x]; exact .merge _ _,by rw [y]; exact .merge _ _⟩))
    · have s := single_core G u (eq ▸ h)
      rw [eq] at s
      exact Or.inl (s.symm.trans (single_core G v h))

abbrev internalArc (u v : C D) := Arc G (.inl u) (.inl v)

/-- An internal directed path containing at least one tree edge (BLS, Definition 1.4). -/
def genealogical (u v : C D) := ∃ a b : C D,
    Relation.ReflTransGen (internalArc G) u a ∧ internalArc G a b ∧
    (∀ j, b ≠ .hybrid j) ∧ Relation.ReflTransGen (internalArc G) b v

theorem genealogy_iff_edges (rank : C D → Fin (Fintype.card A))
    (ties : ∀ u v, rank u=rank v ↔ immediateEvent G u v) :
    (∀ u v, genealogical G u v → rank u<rank v) ↔
      (∀ u v, internalArc G u v → (∀ j,v≠.hybrid j) → rank u<rank v) := by
  constructor
  · intro h u v arc tree
    exact h u v ⟨u,v,.refl,arc,tree,.refl⟩
  · intro h
    have weak (u v : C D) (arc : internalArc G u v) : rank u≤rank v := by
      by_cases ret : ∃ j, v=.hybrid j
      · exact ((ties _ _).2 (Or.inr (Or.inl ⟨arc,ret⟩))).le
      · exact (h _ _ arc (fun j eq => ret ⟨j,eq⟩)).le
    have path (u v : C D) (walk : Relation.ReflTransGen (internalArc G) u v) : rank u≤rank v := by
      induction walk with
      | refl => exact le_rfl
      | tail _ arc ih => exact ih.trans (weak _ _ arc)
    rintro u v ⟨a,b,left,arc,tree,right⟩
    exact (lt_of_le_of_lt (path _ _ left) (h _ _ arc tree)).trans_le (path _ _ right)

end BinaryRealization
