module

public import UniversalMinimum.Basic

/-!
The paired upper-profile and forbidden-profile certificate adapts the checker
in clifton2023.1-universal-tree-height of this repository, commit ccfee20e62971eb6f8e7fab7135b9228f17f5255,
licensed under Apache-2.0. The use of two independent budget parameters lets
the same proof check different target orders and different cutoffs.
-/

@[expose] public section

namespace UniversalMinimum.Certificate

structure Entry where
  d : Nat
  a : Nat
  b : Nat

def sub (a b : Nat) := a &&& b == a

def join (x y : Entry) := x.d ||| y.d ||| (x.a &&& y.b) ||| (x.b &&& y.a)

theorem sub_iff {d u : Nat} : sub d u=true ↔ ∀i,d.testBit i=true → u.testBit i=true := by
  simp only [sub,beq_iff_eq,Nat.eq_iff_testBit_eq,Nat.testBit_and]
  constructor
  · intro h i di
    simpa [di] using h i
  · intro h i; cases di:d.testBit i <;> simp [di,h i]

theorem EmbParts {l r H : Tree} (e : Emb (.node l r) H) : Emb l H ∧ Emb r H :=
  ⟨(Emb.left (.refl l)).trans e,(Emb.right (.refl r)).trans e⟩

theorem EmbCases {l r A B : Tree} (e : Emb (.node l r) (.node A B)) :
    Emb (.node l r) A ∨ Emb (.node l r) B ∨ (Emb l A ∧ Emb r B) ∨ (Emb r A ∧ Emb l B) :=
  Emb.node_iff.mp e

theorem swap_emb {T A B : Tree} : Emb T (.node A B) ↔ Emb T (.node B A) :=
  ⟨fun e=>e.trans (.flip (.refl B) (.refl A)),fun e=>e.trans (.flip (.refl A) (.refl B))⟩

structure ChildRule (w:ℕ) where
  i : Fin w
  l : Fin w
  r : Fin w
  deriving DecidableEq

/-- A finite family closed under taking daughters, with upper and forbidden
profile tables. Index zero represents the leaf. -/
structure Data (w:ℕ) [NeZero w] where
  cutoff : ℕ
  limit : ℕ
  cutoff_le : cutoff ≤ limit
  enough : limit < 2*(cutoff+1)
  pat : Fin w → Tree
  rules : List (ChildRule w)
  smallFront : ℕ → List Entry
  forb : ℕ → List ℕ
  zero_leaf : pat 0=.leaf
  rows_correct : ∀r∈rules, pat r.i=.node (pat r.l) (pat r.r)
  index_covered : ∀i:Fin w,i=0 ∨ ∃r∈rules,r.i=i

variable {w:ℕ} [NeZero w] (C : Data w)

def projected (x : Entry) : Bool := C.rules.all fun r =>
  (!x.d.testBit r.l || x.a.testBit r.i) && (!x.d.testBit r.r || x.b.testBit r.i)

def little (a b : Nat) := (C.smallFront a).all fun x => (C.smallFront b).all fun y =>
  (C.smallFront (a+b)).any fun z => sub (join x y) z.d

def forbidSmall (n : Nat) := (C.forb n).all fun t => (C.smallFront n).all fun x => !(sub t x.d)

/-- A larger daughter must display at least one member of this pair.
An equal pair represents a singleton requirement. -/
def must (x : Entry) (r : ChildRule w) : Option (Fin w × Fin w) :=
  if x.d.testBit r.i then none
  else if x.a.testBit r.i then
    if x.b.testBit r.i then some (r.r,r.l) else some (r.r,r.r)
  else if x.b.testBit r.i then some (r.l,r.l) else some (r.i,r.i)

def forced (x : Entry) : List (ChildRule w) → List ℕ
  | [] => [0]
  | r::rs =>
    let tail := forced x rs
    match must x r with
    | none => tail
    | some (a,b) =>
      let first := tail.map (fun m=>m ||| 2^a.val)
      if a=b then first else first ++ tail.map (fun m=>m ||| 2^b.val)

def blocks (a b : Nat) : Bool := (C.forb (a+b)).all fun t =>
  let req := C.rules.filter fun r => t.testBit r.i
  (C.smallFront a).all fun x =>
    (forced x req).all fun t => (C.forb b).any fun low => sub low t

def layer (n : Nat) := if n≤C.cutoff then
  (C.smallFront n).all (projected C) && forbidSmall C n &&
  (List.range (n/2+1)).all (fun a => a==0 || little C a (n-a))
  else (List.range (n/2+1)).all (fun a => a==0 || blocks C a (n-a))

def Upper (d:ℕ) (H:Tree) := ∀ i:Fin w, Emb (C.pat i) H → d.testBit i=true
def Contains (t:ℕ) (H:Tree) := ∀ i:ℕ,t.testBit i=true → ∃j:Fin w,j.val=i ∧ Emb (C.pat j) H

theorem contains_at {t H} (h:Contains C t H) (i:Fin w) (b:t.testBit i=true) : Emb (C.pat i) H := by
  obtain ⟨j,eq,e⟩:=h i b
  exact (Fin.ext eq : j=i) ▸ e

theorem fields {x:Entry} (pr:projected C x=true) {r:ChildRule w} (m:r∈C.rules) :
    (x.d.testBit r.l=true → x.a.testBit r.i=true) ∧
    (x.d.testBit r.r=true → x.b.testBit r.i=true) := by
  have z:=List.all_eq_true.mp pr r m
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at z
  exact ⟨fun y=>z.1.resolve_left (by simp [y]),fun y=>z.2.resolve_left (by simp [y])⟩

theorem join_bound {A B:Tree} {x y:Entry} (ax:Upper C x.d A) (by':Upper C y.d B)
    (px:projected C x=true) (py:projected C y=true) : Upper C (join x y) (.node A B) := by
  intro i e
  simp only [join,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  rcases C.index_covered i with rfl|⟨r,m,rfl⟩
  · exact .inl (.inl (.inl (ax 0 (C.zero_leaf ▸ Emb.leaf _))))
  · have id:=C.rows_correct r m
    rcases EmbCases (id ▸ e) with ha|hb|⟨al,br⟩|⟨ar,bl⟩
    · exact .inl (.inl (.inl (ax _ (id ▸ ha))))
    · exact .inl (.inl (.inr (by' _ (id ▸ hb))))
    · exact .inl (.inr ⟨(fields C px m).1 (ax _ al),(fields C py m).2 (by' _ br)⟩)
    · exact .inr ⟨(fields C px m).2 (ax _ ar),(fields C py m).1 (by' _ bl)⟩

theorem must_sound {A B:Tree} {x:Entry} (up:Upper C x.d A) (px:projected C x=true)
    {r:ChildRule w} (mem:r∈C.rules) (demand:Emb (C.pat r.i) (.node A B))
    {j k : Fin w} (selected:must x r=some (j,k)) : Emb (C.pat j) B ∨ Emb (C.pat k) B := by
  have shape:=C.rows_correct r mem
  obtain ⟨pl,pr⟩:=fields C px mem
  unfold must at selected
  split at selected
  · contradiction
  · rename_i nothere
    have options:= (EmbCases (shape ▸ demand)).resolve_left (fun h=>nothere (up r.i (shape ▸ h)))
    split at selected
    · split at selected
      · simp only [Option.some.injEq,Prod.mk.injEq] at selected
        obtain ⟨rfl,rfl⟩:=selected
        rcases options with e|⟨_,e⟩|⟨_,e⟩
        · exact .inl (EmbParts e).2
        · exact .inl e
        · exact .inr e
      · rename_i noR
        simp only [Option.some.injEq,Prod.mk.injEq] at selected
        obtain ⟨rfl,rfl⟩:=selected
        rcases options with e|⟨_,e⟩|⟨bad,_⟩
        · exact .inl (EmbParts e).2
        · exact .inl e
        · exact (noR (pr (up _ bad))).elim
    · rename_i noL
      split at selected
      · simp only [Option.some.injEq,Prod.mk.injEq] at selected
        obtain ⟨rfl,rfl⟩:=selected
        rcases options with e|⟨bad,_⟩|⟨_,e⟩
        · exact .inl (EmbParts e).1
        · exact (noL (pl (up _ bad))).elim
        · exact .inl e
      · rename_i noR
        simp only [Option.some.injEq,Prod.mk.injEq] at selected
        obtain ⟨rfl,rfl⟩:=selected
        rcases options with e|⟨bad,_⟩|⟨bad,_⟩
        · exact .inl (shape.symm ▸ e)
        · exact (noL (pl (up _ bad))).elim
        · exact (noR (pr (up _ bad))).elim

theorem insert_contains {m:ℕ} {B:Tree} (lo : Contains C m B) {i:Fin w}
    (e : Emb (C.pat i) B) : Contains C (m ||| 2^i.val) B := by
  intro j bit
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at bit
  rcases bit with bit|rfl
  · exact lo j bit
  · exact ⟨i,rfl,e⟩

theorem forced_bound {A B:Tree} {x:Entry} (up:Upper C x.d A) (px:projected C x=true)
    {rs:List (ChildRule w)} (good:∀r∈rs,r∈C.rules)
    (has:∀r∈rs,Emb (C.pat r.i) (.node A B)) :
    ∃ t ∈ forced x rs, Contains C t B := by
  induction rs with
  | nil =>
    refine ⟨0,by simp [forced],?_⟩
    intro _ h
    simp at h
  | cons r rs ih =>
    obtain ⟨m,pos,seen⟩ := ih (fun s sm => good s (List.mem_cons_of_mem _ sm))
      (fun s sm => has s (List.mem_cons_of_mem _ sm))
    cases eq : must x r with
    | none =>
      simp only [forced,eq]
      exact ⟨m,pos,seen⟩
    | some p =>
      obtain ⟨a,b⟩ := p
      simp only [forced,eq]
      rcases must_sound C up px (good r List.mem_cons_self) (has r List.mem_cons_self) eq with ha | hb
      · by_cases same : a=b
        · simp only [ite_eq_left same]
          exact ⟨m ||| 2^a.val,List.mem_map_of_mem pos,insert_contains C seen ha⟩
        · simp only [ite_eq_right same]
          exact ⟨m ||| 2^a.val,List.mem_append_left _ (List.mem_map_of_mem pos),insert_contains C seen ha⟩
      · by_cases same : a=b
        · subst b
          rw [ite_eq_left rfl]
          exact ⟨m ||| 2^a.val,List.mem_map_of_mem pos,insert_contains C seen hb⟩
        · simp only [ite_eq_right same]
          exact ⟨m ||| 2^b.val,List.mem_append_right _ (List.mem_map_of_mem pos),insert_contains C seen hb⟩

/-- A certificate records upper profiles at the small sizes and forbidden
requirements up through its full budget. -/
def Safe (H:Tree) :=
  (leaves H≤C.cutoff → ∃x∈C.smallFront (leaves H), Upper C x.d H) ∧
  (leaves H≤C.limit → ∀ t∈C.forb (leaves H), ¬Contains C t H)

theorem projected_member (cert : ∀n≤C.limit,layer C n=true) {i:ℕ} (small:i≤C.cutoff)
    {x:Entry} (m:x∈C.smallFront i) : projected C x=true := by
  have ck := cert i (small.trans C.cutoff_le)
  simp only [layer,ite_eq_left small,Bool.and_eq_true] at ck
  exact List.all_eq_true.mp ck.1.1 x m

theorem safe_join (cert:∀n≤C.limit,layer C n=true) {A B:Tree} (ord:leaves A≤leaves B)
    (ha:Safe C A) (hb:Safe C B) : Safe C (.node A B) := by
  let a:=leaves A
  let b:=leaves B
  let n:=a+b
  have an:a≤b:=ord
  have pos:0<a:=leaves_pos _
  have eq:n-a=b:=by dsimp [n];omega
  have mem:a∈List.range (n/2+1):=by simp only [List.mem_range];dsimp [n];omega
  have nonzero:(a==0)=false:=by simp [show a≠0 by omega]
  have good (small:n≤C.cutoff) : ∃x∈C.smallFront n, Upper C x.d (.node A B) := by
    have al:a≤C.cutoff:=by dsimp [n] at small;omega
    have bl:b≤C.cutoff:=by dsimp [n] at small;omega
    obtain ⟨x,xm,xu⟩:=ha.1 al
    obtain ⟨y,ym,yu⟩:=hb.1 bl
    have ck := cert n (small.trans C.cutoff_le)
    simp only [layer,ite_eq_left small,Bool.and_eq_true] at ck
    have step:=List.all_eq_true.mp ck.2 a mem
    simp only [nonzero,Bool.false_or,eq] at step
    obtain ⟨z,zm,sub'⟩:=List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp step x xm) y ym)
    exact ⟨z,zm,fun i e=>sub_iff.mp sub' i (join_bound C xu yu (projected_member C cert al xm)
          (projected_member C cert bl ym) i e)⟩
  refine ⟨good,?_⟩
  change n≤C.limit → ∀t∈C.forb n,¬Contains C t (.node A B)
  intro ns t tm both
  have ck:=cert n ns
  by_cases small:n≤C.cutoff
  · obtain ⟨x,xm,xu⟩:=good small
    simp only [layer,ite_eq_left small,Bool.and_eq_true] at ck
    have fail:=List.all_eq_true.mp (List.all_eq_true.mp ck.1.2 t tm) x xm
    have inc:sub t x.d=true:=sub_iff.mpr (fun i bit=>by obtain ⟨j,rfl,e⟩:=both i bit;exact xu j e)
    simp [inc] at fail
  · have al:a≤C.cutoff:=by have enough := C.enough; dsimp [n] at ns; omega
    have bl:b≤C.limit:=by dsimp [n] at ns;omega
    obtain ⟨x,xm,xu⟩:=ha.1 al
    simp only [layer,ite_eq_right small] at ck
    have step:=List.all_eq_true.mp ck a mem
    simp only [nonzero,Bool.false_or,eq] at step
    obtain ⟨k,kpick,nec⟩ := forced_bound C xu (projected_member C cert al xm)
      (rs:=C.rules.filter (fun r=>t.testBit r.i)) (fun r hr=>(List.mem_filter.mp hr).1)
      (fun r hr=>contains_at C both r.i (List.mem_filter.mp hr).2)
    have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp step t tm) x xm) k kpick
    obtain ⟨s,sm,inc⟩ := List.any_eq_true.mp row
    exact hb.2 bl s sm (fun i bit=>nec i (sub_iff.mp inc i bit))

theorem safe_all (cert:∀n≤C.limit,layer C n=true) (base:Safe C .leaf) (H:Tree) : Safe C H := by
  induction H with
  | leaf=>exact base
  | node a b ha hb=>
    rcases le_total (leaves a) (leaves b) with h|h
    · exact safe_join C cert h ha hb
    have rev:=safe_join C cert h hb ha
    have eq:leaves (.node a b)=leaves (.node b a):=Nat.add_comm ..
    constructor
    · intro lim;obtain ⟨x,xm,xu⟩:=rev.1 (eq ▸ lim)
      exact ⟨x,eq ▸ xm,fun i e=>xu i (swap_emb.mp e)⟩
    · intro lim t m both
      apply rev.2 (eq ▸ lim) t (eq ▸ m)
      intro i bit;obtain ⟨j,v,e⟩:=both i bit
      exact ⟨j,v,swap_emb.mp e⟩

end UniversalMinimum.Certificate
