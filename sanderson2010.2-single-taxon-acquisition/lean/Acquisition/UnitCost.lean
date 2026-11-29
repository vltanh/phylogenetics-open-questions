module
public import Acquisition.Cover

@[expose] public section
namespace Acquisition.UnitCost
open Finset

variable {U I : Type*} [DecidableEq U]

/-- Fixed quartet rows are present exactly when they omit one of the two
designated taxa. The three-anchor row is present separately. -/
inductive Row (X I : Type*) [DecidableEq X] where
  | fixed (Q : {L : Finset (Taxon X) // L.card=4 ∧ ¬(Taxon.a∈L ∧ Taxon.b∈L)})
  | anchors
  | candidate (i : I)

noncomputable instance {X : Type*} {I : Type*} [DecidableEq X] : DecidableEq (Row X I) :=
  Classical.decEq _

def initial {m : ℕ} (S : I → Set U) (r : Row (U×Fin m) I) (t : Taxon (U×Fin m)) : Prop :=
  Row.rec (motive := fun _ => Prop)
    (fun Q => t∈Q.val)
    (Taxon.rec (motive := fun _ => Prop) True True True (fun _ => False) t)
    (fun i => Taxon.rec (motive := fun _ => Prop) False True True (fun p => p.1∈S i) t) r

abbrev Edits (U I : Type*) [DecidableEq U] (m : ℕ) := Finset (Row (U×Fin m) I × Taxon (U×Fin m))

def augmented {m : ℕ} (S : I → Set U) (P : Edits U I m)
    (r : Row (U×Fin m) I) (t : Taxon (U×Fin m)) : Prop := initial S r t ∨ (r,t)∈P

def baseQuartet {m : ℕ} : Row (U×Fin m) I → Finset (Taxon (U×Fin m))
  | .fixed Q => Q.val
  | _ => ∅

/-- Every purchase can contribute its taxon once and can affect at most four
original taxa of its fixed quartet. Candidate rows are accounted for separately. -/
noncomputable def touched {m : ℕ} (P : Edits U I m) : Finset (Taxon (U×Fin m)) :=
  P.image Prod.snd ∪ (P.image Prod.fst).biUnion baseQuartet

theorem touched_card {m : ℕ} (P : Edits U I m) :
    (touched P).card ≤ 5*P.card := by
  have room (r : Row (U×Fin m) I) : (baseQuartet r).card ≤ 4 := by
    cases r with
    | fixed q => have := q.property.1; simp [baseQuartet,this]
    | anchors => simp [baseQuartet]
    | candidate _ => simp [baseQuartet]
  unfold touched
  have first : (P.image Prod.snd).card ≤ P.card := card_image_le
  have rows : (P.image Prod.fst).card ≤ P.card := card_image_le
  have total := card_union_le (P.image Prod.snd) ((P.image Prod.fst).biUnion baseQuartet)
  have union := card_biUnion_le (s:=P.image Prod.fst) (t:=baseQuartet)
  have byRow : ∑ r ∈ P.image Prod.fst, (baseQuartet r).card ≤ 4*(P.image Prod.fst).card := by
    have compare := sum_le_sum (s:=P.image Prod.fst) (fun r _ => room r)
    simpa [Nat.mul_comm] using compare
  omega

noncomputable def activated [Fintype I] {m : ℕ} (P : Edits U I m) : Finset I := by
  classical
  exact univ.filter (fun i => (Row.candidate i, Taxon.a)∈P)

theorem activated_iff [Fintype I] {m : ℕ} {P : Edits U I m} (i : I) :
    i∈activated P ↔ (Row.candidate i,Taxon.a)∈P := by
  simp [activated]

theorem activated_card [Fintype I] {m : ℕ} (P : Edits U I m) :
    (activated P).card ≤ P.card := by
  let f : I ↪ Row (U×Fin m) I × Taxon (U×Fin m) :=
    ⟨fun i => (.candidate i,.a),fun _ _ h => Row.candidate.inj (congrArg Prod.fst h)⟩
  have sub : (activated P).map f ⊆ P := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
    exact (activated_iff i).mp hi
  simpa using card_le_card sub

/-- A required taxon is forced to co-occur with the first two anchors by
the partition that isolates those three taxa. The third anchor is the fourth block. -/
theorem forces_joint_row {X L : Type*} [DecidableEq X] (M : L → Taxon X → Prop)
    (h : FourWay M) (x : X) : ∃ r, M r .a ∧ M r .b ∧ M r (.item x) := by
  let f (z : Taxon X) : Fin 4 :=
    if z=.a then 0 else if z=.b then 1 else if z=.item x then 2 else 3
  have onto : Function.Surjective f := by
    intro j
    fin_cases j
    · exact ⟨.a,by simp [f]⟩
    · exact ⟨.b,by simp [f]⟩
    · exact ⟨.item x,by simp [f]⟩
    · exact ⟨.c,by simp [f]⟩
  obtain ⟨row,hit⟩ := h f onto
  have singleton (z : Taxon X) :
      (f z=0 → z=.a) ∧ (f z=1 → z=.b) ∧ (f z=2 → z=.item x) := by
    cases z with
    | a | b | c => simp [f]
    | item y => by_cases he : y=x <;> simp [f,he]
  obtain ⟨ta,ha,ea⟩ := hit 0
  obtain ⟨tb,hb,eb⟩ := hit 1
  obtain ⟨t,ht,et⟩ := hit 2
  rw [(singleton ta).1 ea] at ha
  rw [(singleton tb).2.1 eb] at hb
  rw [(singleton t).2.2 et] at ht
  exact ⟨row,ha,hb,ht⟩

/-- If x lies in no activated set, all its clones must be charged to
purchased taxa or modified fixed quartets. -/
theorem clones_touched [Fintype I] {m : ℕ} (S : I → Set U) (P : Edits U I m)
    (h : FourWay (augmented S P)) (x : U)
    (missing : ∀ i∈activated P, x∉S i) (j : Fin m) :
    Taxon.item (x,j)∈touched P := by
  obtain ⟨r,ha,hb,ht⟩ := forces_joint_row _ h (x,j)
  rcases ht with before|after
  · cases r with
    | anchors => exact before.elim
    | candidate i =>
      have bought : (Row.candidate i,Taxon.a)∈P := ha.resolve_left (by simp [initial])
      exact (missing i ((activated_iff i).mpr bought) before).elim
    | fixed q =>
      have affected : Row.fixed q ∈ P.image Prod.fst := by
        rcases ha with a₀|a₁
        · rcases hb with b₀|b₁
          · exact (q.property.2 ⟨a₀,b₀⟩).elim
          · exact mem_image.mpr ⟨(_,Taxon.b),b₁,rfl⟩
        · exact mem_image.mpr ⟨(_,Taxon.a),a₁,rfl⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,affected,before⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨(r,Taxon.item (x,j)),after,rfl⟩)

theorem small_edits_cover [Fintype I] {m : ℕ} (S : I → Set U) (P : Edits U I m)
    (h : FourWay (augmented S P)) (cheap : 5*P.card < m) :
    Covers S (activated P : Set I) := by
  classical
  intro x
  by_contra! notCovered
  have hit (j : Fin m) : Taxon.item (x,j)∈touched P :=
    clones_touched S P h x notCovered j
  let clones : Fin m ↪ Taxon (U×Fin m) :=
    ⟨fun j => .item (x,j),fun i j e => (Prod.mk.inj (Taxon.item.inj e)).2⟩
  have sub : (univ.map clones) ⊆ touched P := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_map.mp hz
    exact hit j
  have le : m≤(touched P).card := by simpa using card_le_card sub
  have upper := touched_card P
  omega

/-- Clone each element 5|U|+1 times. Any successful unconstrained purchase
plan returns a cover at no larger cost, even if it edits fixed loci. -/
theorem recover_cover [Fintype U] [Fintype I] (S : I → Set U)
    (coverable : ∀ x, ∃ i, x∈S i)
    (P : Edits U I (5*Fintype.card U+1)) (h : FourWay (augmented S P)) :
    ∃ C : Finset I, Covers S (C : Set I) ∧ C.card≤P.card := by
  classical
  by_cases cheap : P.card ≤ Fintype.card U
  · exact ⟨activated P, small_edits_cover S P h (by omega),activated_card P⟩
  · choose pick yes using coverable
    refine ⟨univ.image pick,fun x=>⟨pick x,mem_image.mpr ⟨x,mem_univ _,rfl⟩,yes x⟩,?_⟩
    exact card_image_le.trans (by simpa using (show Fintype.card U≤P.card by omega))

def candidateCell {m : ℕ} : I ↪ Row (U×Fin m) I × Taxon (U×Fin m) :=
  ⟨fun i => (.candidate i,Taxon.a),fun _ _ h => Row.candidate.inj (congrArg Prod.fst h)⟩

/-- From a finite cover, change exactly the a cell in each selected locus. -/
def canonicalEdits {m : ℕ} (C : Finset I) : Edits U I m := C.map candidateCell

theorem canonical_card {m : ℕ} (C : Finset I) : (canonicalEdits (U:=U) (m:=m) C).card=C.card :=
  card_map _

theorem canonical_bought {m : ℕ} (C : Finset I) (i : I) (hi : i∈C) :
    (Row.candidate i,Taxon.a)∈canonicalEdits (U:=U) (m:=m) C :=
  mem_map.mpr ⟨i,hi,rfl⟩

/-- Lift an identified transversal omitting one anchor to its literal quartet row. -/
theorem quartet_witness {m : ℕ} (S : I → Set U) (P : Edits U I m)
    (f : Taxon (U×Fin m) → Fin 4) (z : Taxon (U×Fin m))
    (omitted : z=Taxon.a ∨ z=Taxon.b) (hit : ∀ j, ∃ t, t≠z ∧ f t=j) :
    ∃ r, ∀ j, ∃ t, augmented S P r t ∧ f t=j := by
  classical
  choose rep avoid hue using hit
  have inj : Function.Injective rep := by
    intro i j eq
    exact (hue i).symm.trans ((congrArg f eq).trans (hue j))
  let Q := univ.image rep
  have card : Q.card=4 := by simp [Q,card_image_of_injective _ inj]
  have notZ : z∉Q := by
    intro hz
    obtain ⟨j,_,eq⟩ := mem_image.mp hz
    exact avoid j eq
  have excluded : ¬(Taxon.a∈Q ∧ Taxon.b∈Q) := by
    intro h
    rcases omitted with rfl|rfl
    · exact notZ h.1
    · exact notZ h.2
  exact ⟨.fixed ⟨Q,card,excluded⟩,fun j => ⟨rep j,Or.inl (mem_image_of_mem _ (mem_univ _)),hue j⟩⟩

theorem cover_achieves {m : ℕ} (S : I → Set U) (C : Finset I)
    (cover : Covers S (C : Set I)) : FourWay (augmented S (canonicalEdits (U:=U) (m:=m) C)) := by
  classical
  have full : Covers (fun i => {x : U×Fin m | x.1∈S i}) (C : Set I) :=
    fun x => cover x.1
  intro f onto
  obtain ⟨r,hit⟩ := (Acquisition.of_cover _ _ full) f onto
  cases r with
  | omitA => exact quartet_witness S _ f Taxon.a (Or.inl rfl) hit
  | omitB => exact quartet_witness S _ f Taxon.b (Or.inr rfl) hit
  | candidate i =>
    refine ⟨.candidate i,?_⟩
    intro j
    obtain ⟨t,pre,hue⟩ := hit j
    refine ⟨t,?_,hue⟩
    cases t with
    | a => exact Or.inr (canonical_bought C i pre)
    | b | c | item _ => exact Or.inl pre
  | anchors =>
    choose rep avail hue using hit
    have inj : Function.Injective rep := by
      intro i j eq
      exact (hue i).symm.trans ((congrArg f eq).trans (hue j))
    have onlyAnchors (j) : rep j∈({Taxon.a,Taxon.b,Taxon.c}:Finset (Taxon (U×Fin m))) := by
      have havePre := avail j
      generalize he : rep j = t at havePre ⊢
      cases t <;> simp_all [present]
    have sub : univ.image rep ⊆ ({Taxon.a,Taxon.b,Taxon.c}:Finset (Taxon (U×Fin m))) := by
      intro z hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      exact onlyAnchors j
    have c := card_le_card sub
    simp [card_image_of_injective _ inj] at c

/-- Each canonical edit really buys a cell missing from the initial matrix. -/
theorem canonical_fresh {m : ℕ} (S : I → Set U) (C : Finset I)
    (e : Row (U×Fin m) I × Taxon (U×Fin m)) (buy : e∈canonicalEdits C) :
    ¬ initial S e.1 e.2 := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp buy
  exact not_false

/-- The unrestricted reduction starts with all pairs co-occurring,
including the pairs involving the three designated taxa. -/
theorem unrestricted_pairwise_initial [Nonempty U] {m : ℕ} (large : 2 ≤ m)
    (S : I → Set U) (x y : Taxon (U×Fin m)) :
    ∃ r, initial S r x ∧ initial S r y := by
  obtain ⟨u⟩ := ‹Nonempty U›
  let p : Taxon (U×Fin m) := .item (u,⟨0,by omega⟩)
  let q : Taxon (U×Fin m) := .item (u,⟨1,by omega⟩)
  have pq : p≠q := by
    intro eq
    have clash := congrArg Fin.val (Prod.mk.inj (Taxon.item.inj eq)).2
    exact Nat.zero_ne_one clash
  have fixedRow (omitted aux : Taxon (U×Fin m)) (h : omitted=.a ∨ omitted=.b)
      (role : aux=.a ∧ omitted=.b ∨ aux=.b ∧ omitted=.a)
      (hx : x≠omitted) (hy : y≠omitted) :
      ∃ r, initial S r x ∧ initial S r y := by
    let four := ({aux,Taxon.c,p,q} : Finset (Taxon (U×Fin m)))
    have cFree : Taxon.c ∉ ({p,q} : Finset (Taxon (U × Fin m))) := by simp [p,q]
    have pFree : p ∉ ({q} : Finset (Taxon (U × Fin m))) := by simpa using pq
    have auxFree : aux ∉ ({Taxon.c,p,q} : Finset (Taxon (U × Fin m))) := by
      rcases role with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [p,q]
    have card : four.card = 4 := by
      unfold four
      rw [card_insert_of_notMem auxFree, card_insert_of_notMem cFree,
        card_insert_of_notMem pFree, card_singleton]
    let pool := ({x,y}:Finset (Taxon (U×Fin m))) ∪ four
    have more : 4≤pool.card := by rw [←card]; exact card_le_card (subset_union_right)
    have pair : ({x,y}:Finset (Taxon (U×Fin m))) ⊆ pool := subset_union_left
    have small : ({x,y}:Finset (Taxon (U×Fin m))).card≤4 :=
      (card_insert_le _ _).trans (by simp)
    obtain ⟨Q,contains,within,size⟩ := exists_subsuperset_card_eq pair small more
    have excluded : omitted∉pool := by
      rcases role with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [pool,four,p,q,Ne.symm hx,Ne.symm hy]
    have admissible : ¬(Taxon.a∈Q ∧ Taxon.b∈Q) := by
      intro both
      rcases h with rfl|rfl
      · exact excluded (within both.1)
      · exact excluded (within both.2)
    exact ⟨.fixed ⟨Q,size,admissible⟩,contains (by simp),contains (by simp)⟩
  by_cases xa : x=.a <;> by_cases ya : y=.a
  · exact ⟨.anchors,by simp [xa,initial],by simp [ya,initial]⟩
  · subst x
    by_cases yb : y=.b
    · exact ⟨.anchors,trivial,by simp [yb,initial]⟩
    · exact fixedRow .b .a (Or.inr rfl) (Or.inl ⟨rfl,rfl⟩) (by simp) yb
  · subst y
    by_cases xb : x=.b
    · exact ⟨.anchors,by simp [xb,initial],trivial⟩
    · exact fixedRow .b .a (Or.inr rfl) (Or.inl ⟨rfl,rfl⟩) xb (by simp)
  · exact fixedRow .a .b (Or.inl rfl) (Or.inr ⟨rfl,rfl⟩) xa ya

theorem unrestricted_budget_iff [Fintype U] [Fintype I] (S : I → Set U)
    (coverable : ∀ x, ∃ i, x∈S i) (B : ℕ) :
    (∃ P : Edits U I (5*Fintype.card U+1), FourWay (augmented S P) ∧ P.card≤B) ↔
    ∃ C : Finset I, Covers S (C : Set I) ∧ C.card≤B := by
  constructor
  · rintro ⟨P,ok,bound⟩
    obtain ⟨C,cover,small⟩ := recover_cover S coverable P ok
    exact ⟨C,cover,small.trans bound⟩
  · rintro ⟨C,cover,bound⟩
    exact ⟨canonicalEdits C,cover_achieves S C cover,by simpa [canonical_card] using bound⟩

end Acquisition.UnitCost
