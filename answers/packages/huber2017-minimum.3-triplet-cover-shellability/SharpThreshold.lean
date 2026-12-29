module

public import ObstructionBound
public import FrozenCaterpillar

@[expose] public noncomputable section
namespace TripletShelling

open Finset
attribute [local instance] Classical.propDecidable

variable {P M : Type*} [DecidableEq P] [Fintype P]

def blocksOf (E : P → P → Prop) : Finset (Finset P) :=
  (univ.powersetCard 3).filter fun t => ∀ a∈t, ∀ b∈t, a≠b → E a b

theorem mem_blocksOf {E : P → P → Prop} {t : Finset P} :
    t ∈ blocksOf E ↔ t.card=3 ∧ ∀ a∈t, ∀ b∈t, a≠b → E a b := by
  simp [blocksOf]

omit [Fintype P] in
private theorem third {t : Finset P} (ht : t.card=3) {a b : P} (ha : a∈t) (hb : b∈t)
    (d : a≠b) : ∃ c, c∈t ∧ c≠a ∧ c≠b ∧ t={a,b,c} := by
  have hb' := mem_erase.mpr ⟨d.symm,hb⟩
  have one : ((t.erase a).erase b).card=1 := by rw [card_erase_of_mem hb',card_erase_of_mem ha,ht]
  obtain ⟨c,hc⟩ := card_eq_one.mp one
  have inside : c∈(t.erase a).erase b := by rw [hc]; simp
  simp only [mem_erase] at inside
  refine ⟨c,inside.2.2,inside.2.1,inside.1,?_⟩
  ext x
  have test : x∈(t.erase a).erase b ↔ x∈({c}:Finset P) := by rw [hc]
  simp only [mem_erase,mem_singleton] at test
  simp only [mem_insert,mem_singleton]
  grind

def graphGeometry (E : P → P → Prop) (df : DiamondFree E) :
    Geometry P (blocksOf E) where
  blocks := Subtype.val
  triple := fun e => (mem_blocksOf.mp e.property).1
  linear := by
    intro e f a b ne ea eb fa fb
    obtain ⟨e3,ec⟩ := mem_blocksOf.mp e.property
    obtain ⟨f3,fc⟩ := mem_blocksOf.mp f.property
    obtain ⟨c,mc,ca,cb,eqc⟩ := third e3 ea eb ne
    obtain ⟨z,mz,za,zb,eqz⟩ := third f3 fa fb ne
    have eq := df a b c z ⟨ec a ea b eb ne,ec a ea c mc ca.symm,ec b eb c mc cb.symm⟩
      ⟨fc a fa b fb ne,fc a fa z mz za.symm,fc b fb z mz zb.symm⟩
    apply Subtype.ext
    rw [eqc,eqz,eq]
  outside := by
    intro e x nx
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ea,na⟩ := mem_inter.mp ha
    obtain ⟨eb,nb⟩ := mem_inter.mp hb
    by_contra d
    obtain ⟨an,ta,xa,ma⟩ := mem_neigh.mp na
    obtain ⟨bn,tb,xb,mb⟩ := mem_neigh.mp nb
    obtain ⟨e3,edges⟩ := mem_blocksOf.mp e.property
    obtain ⟨c,mc,ca,cb,_⟩ := third e3 ea eb d
    have ax := (mem_blocksOf.mp ta.property).2 a ma x xa an
    have bx := (mem_blocksOf.mp tb.property).2 b mb x xb bn
    have eq := df a b x c ⟨edges a ea b eb d,ax,bx⟩
      ⟨edges a ea b eb d,edges a ea c mc ca.symm,edges b eb c mc cb.symm⟩
    exact nx (eq ▸ mc)

/-- If precisely n-2 triangles occur in a graph and no edge has two
common neighbors, then at least fourteen vertices are necessary. -/
theorem graph_lower (E : P → P → Prop) (df : DiamondFree E)
    (lo : 4≤Fintype.card P) (sparse : (blocksOf E).card+2=Fintype.card P) :
    14≤Fintype.card P :=
  (graphGeometry E df).at_least_fourteen lo (by simpa using sparse)

/-- Every four-leaf restriction of a binary tree has one of three quartet
splits. Equality of the medians across the paired leaves expresses that split. -/
def QuartetMedians (med : Finset P → M) : Prop :=
  ∀ a b x y : P, a≠b → a≠x → a≠y → b≠x → b≠y → x≠y →
    med {a,b,x}=med {a,b,y} ∨ med {a,x,b}=med {a,x,y} ∨ med {a,y,b}=med {a,y,x}

def splits (med : Finset P → M) (a b x y : P) : Prop := med {a,b,x} ≠ med {a,b,y}

theorem triangle_in {E : P → P → Prop} (sym : ∀ x y,E x y → E y x)
    (irr : ∀ x,¬E x x) {a b c : P} (t : Triangle E a b c) : {a,b,c} ∈ blocksOf E := by
  obtain ⟨ab,ac,bc⟩ := t
  have d : a≠b ∧ a≠c ∧ b≠c := by grind
  apply mem_blocksOf.mpr
  constructor
  · simp [d.1,d.2.1,d.2.2]
  · simp only [mem_insert,mem_singleton]
    grind

/-- The first-step criterion in a sparse median system. -/
theorem stalled_iff {E : P → P → Prop} (sym : ∀ x y,E x y→E y x) (irr : ∀ x,¬E x x)
    {med : Finset P → M} (quartet : QuartetMedians med)
    (sparse : Set.InjOn med (↑(blocksOf E))) :
    ¬HasStep E (splits med) ↔ DiamondFree E := by
  refine ⟨?_,fun df => no_step_for_any_tree E df _⟩
  intro stuck a b x y tx ty
  by_contra ne
  have da : a≠b ∧ a≠x ∧ a≠y ∧ b≠x ∧ b≠y := by unfold Triangle at *; grind
  have bx := triangle_in sym irr tx
  have by' := triangle_in sym irr ty
  have differs : splits med a b x y := by
    intro eq
    have same := sparse bx by' eq
    have test := (Finset.ext_iff.mp same) x
    simp only [Finset.mem_insert,Finset.mem_singleton] at test
    grind
  apply stuck
  refine ⟨a,b,x,y,ne,?_,tx,ty,differs⟩
  intro xy
  have existsX : {a,x,y} ∈ blocksOf E := triangle_in sym irr ⟨tx.2.1,ty.2.1,xy⟩
  rcases quartet a b x y da.1 da.2.1 da.2.2.1 da.2.2.2.1 da.2.2.2.2 ne with h|h|h
  · exact differs h
  · have left : {a,x,b} ∈ blocksOf E := triangle_in sym irr ⟨tx.2.1,tx.1,sym _ _ tx.2.2⟩
    have bad := sparse left existsX h
    have test := (Finset.ext_iff.mp bad) b
    simp only [Finset.mem_insert,Finset.mem_singleton] at test
    grind
  · have left : {a,y,b} ∈ blocksOf E := triangle_in sym irr ⟨ty.2.1,ty.1,sym _ _ ty.2.2⟩
    have right : {a,y,x} ∈ blocksOf E := triangle_in sym irr ⟨ty.2.1,tx.2.1,sym _ _ xy⟩
    have bad := sparse left right h
    have test := (Finset.ext_iff.mp bad) b
    simp only [Finset.mem_insert,Finset.mem_singleton] at test
    grind

theorem stalled_lower {E : P → P → Prop} (sym : ∀ x y,E x y→E y x) (irr : ∀ x,¬E x x)
    {med : Finset P → M} (quartet : QuartetMedians med) (sparse : Set.InjOn med (↑(blocksOf E)))
    (stuck : ¬HasStep E (splits med)) (lo : 4≤Fintype.card P)
    (size : (blocksOf E).card+2=Fintype.card P) : 14≤Fintype.card P :=
  graph_lower E ((stalled_iff sym irr quartet sparse).mp stuck) lo size

end TripletShelling
