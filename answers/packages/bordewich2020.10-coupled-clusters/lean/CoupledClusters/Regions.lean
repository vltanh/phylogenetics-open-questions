module

public import CoupledClusters.Build

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}

abbrev Below (K : Template) (t : Row) := Relation.ReflTransGen (selected K t)

lemma block_tip :
    block P K t c (.inl x) = if x ∈ P.taxa ∧ K.home x = c then {x} else ∅ := rfl

lemma slot_inj {s r : Bool} : slot i s = slot j r ↔ i = j ∧ s = r := by
  cases s <;> cases r <;> simp [slot] <;> omega

lemma block_slot (s : Bool) :
    block P K t c (slot j s) =
    if selected K t c j ∧ K.choice t j = s then region P K t j else ∅ := by
  unfold slot
  rw [block]
  have dv : (2*j + if s then 1 else 0)/2 = j := by split <;> omega
  change (if 0 < _ ∧ _ then _ else _) = _
  simp only [dv]
  change (if 0 < j ∧ j ≤ K.rank ∧ K.donor j (K.choice t j) = c ∧ slot j (K.choice t j) = slot j s
    then region P K t j else ∅) = _
  simp [slot_inj,selected,and_assoc]

lemma sym_tip : Sum.inl x ∈ symbols P K c ↔ x ∈ P.taxa ∧ K.home x = c := by
  simp [symbols,tips,slot]

lemma sym_slot {s : Bool} : slot j s ∈ symbols P K c ↔
    0 < j ∧ j ≤ K.rank ∧ K.donor j s = c := by
  have ht (Z : Finset ℕ) : slot j s ∉ tips Z := by simp [tips,slot]
  simp only [symbols,mem_union,ht,false_or,mem_biUnion,mem_filter,mem_range,mem_image,
    mem_univ,true_and,slot_inj]
  simp only [Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,⟨h,m⟩,r,don,rfl,rfl⟩
    exact ⟨m,h,don⟩
  · rintro ⟨m,h,don⟩
    exact ⟨j,⟨h,m⟩,s,don,rfl,rfl⟩

lemma symbol_cases (h : a ∈ symbols P K c) :
    (∃ x ∈ P.taxa, K.home x = c ∧ a = .inl x) ∨
    ∃ j, 0 < j ∧ j ≤ K.rank ∧ ∃ s, K.donor j s = c ∧ a = slot j s := by
  rcases mem_union.mp h with m|m
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact Or.inl ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,rfl⟩
  obtain ⟨j,hj,m⟩ := mem_biUnion.mp m
  obtain ⟨s,hs,rfl⟩ := mem_image.mp m
  exact Or.inr ⟨j,(mem_filter.mp hj).2,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1),
    s,(mem_filter.mp hs).2,rfl⟩

lemma block_mem (h : (block P K t c a).Nonempty) : a ∈ symbols P K c := by
  cases a with
  | inl x =>
    rw [block] at h
    split at h
    next m => exact sym_tip.mpr m
    next => simp at h
  | inr x =>
    simp only [block] at h
    split at h
    next m => exact m.2.2.2 ▸ sym_slot.mpr ⟨m.1,m.2.1,m.2.2.1⟩
    next => simp at h

lemma mem_region : x ∈ region P K t c ↔ x ∈ P.taxa ∧ Below K t c (K.home x) := mem_filter

lemma selected_increases (l : Layout P K) (h : selected K t c j) : c < j :=
  h.2.2 ▸ l.donor _ h.1 h.2.1 _

lemma below_le (l : Layout P K) (h : Below K t c d) : c ≤ d := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact le_trans ih (selected_increases l e).le

lemma root_below (l : Layout P K) (h : c ≤ K.rank) : Below K t 0 c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases m : c = 0
    · exact m.symm ▸ Relation.ReflTransGen.refl
    have lt := l.donor c (Nat.pos_of_ne_zero m) h (K.choice t c)
    exact .tail (ih _ lt (lt.le.trans h)) ⟨Nat.pos_of_ne_zero m,h,rfl⟩

lemma reg_root (l : Layout P K) : region P K t 0 = P.taxa :=
  Subset.antisymm (filter_subset _ _) fun x hx => mem_region.mpr ⟨hx,root_below l (l.home x hx)⟩

lemma below_comp (p : Below K t c i) (q : Below K t d i) :
    Below K t c d ∨ Below K t d c := by
  induction p with
  | refl => exact Or.inr q
  | tail r h ih =>
    rcases q.cases_tail with rfl|⟨w,r',h'⟩
    · exact Or.inl (r.tail h)
    exact ih ((h'.2.2.symm.trans h.2.2) ▸ r')

lemma region_mono (p : Below K t c d) : region P K t d ⊆ region P K t c :=
  fun _ h => mem_region.mpr ⟨(mem_region.mp h).1,p.trans (mem_region.mp h).2⟩

lemma block_sub (ha : a ∈ symbols P K c) :
    block P K t c a ⊆ region P K t c := by
  rcases symbol_cases ha with ⟨x,hx,h,rfl⟩|⟨j,_,_,s,_,rfl⟩
  · rw [block_tip,ite_eq_left ⟨hx,h⟩,singleton_subset_iff,mem_region,h]
    exact ⟨hx,.refl⟩
  · rw [block_slot]
    split
    next m => exact region_mono (.single m.1)
    next => exact empty_subset _

lemma reg_block (p : Below K t c d) (h : c ≠ d) :
    ∃ a ∈ symbols P K c, region P K t d ⊆ block P K t c a := by
  obtain ⟨j,e,q⟩ := p.cases_head.resolve_left h
  refine ⟨slot j (K.choice t j),sym_slot.mpr e,?_⟩
  rw [block_slot,ite_eq_left ⟨e,rfl⟩]
  exact region_mono q

lemma visible (h : x ∈ block P K t c a) :
    a = .inl x ∧ K.home x = c ∨
    ∃ j, a = slot j (K.choice t j) ∧ selected K t c j ∧ Below K t j (K.home x) := by
  rcases symbol_cases (block_mem ⟨_,h⟩) with ⟨y,hy,m,rfl⟩|⟨j,_,_,s,_,rfl⟩
  · rw [block_tip,ite_eq_left ⟨hy,m⟩,mem_singleton] at h
    exact Or.inl (h.symm ▸ And.intro rfl m)
  rw [block_slot] at h
  split at h
  next a => exact Or.inr ⟨j,congrArg _ a.2.symm,a.1,(mem_region.mp h).2⟩
  next => simp at h

lemma sibling_eq (l : Layout P K) (a : selected K t c i) (b : selected K t c j)
    (p : Below K t i j) : i = j := by
  rcases p.cases_tail with eq|⟨w,q,e⟩
  · exact eq.symm
  have h : w = c := e.2.2.symm.trans b.2.2
  exact (not_le_of_gt (selected_increases l a) (h ▸ below_le l q)).elim

lemma block_unique (l : Layout P K) (u : x ∈ block P K t c a) (v : x ∈ block P K t c b) :
    a = b := by
  rcases visible u with ⟨rfl,h⟩|⟨i,rfl,a,p⟩ <;>
    rcases visible v with ⟨rfl,g⟩|⟨j,rfl,b,q⟩
  · rfl
  · exact (not_le_of_gt (selected_increases l b) (h ▸ below_le l q)).elim
  · exact (not_le_of_gt (selected_increases l a) (g ▸ below_le l p)).elim
  have eq := (below_comp p q).elim (sibling_eq l a b) (fun h => (sibling_eq l b a h).symm)
  rw [eq]

lemma region_mass :
    mass P K t c (symbols P K c) = region P K t c := by
  refine Subset.antisymm (biUnion_subset.mpr (fun _ ha => block_sub ha)) ?_
  intro x hx
  obtain ⟨m,p⟩ := mem_region.mp hx
  rcases p.cases_head with h|⟨j,e,q⟩
  · refine mem_biUnion.mpr ⟨.inl x,sym_tip.mpr ⟨m,h.symm⟩,?_⟩
    rw [block_tip,ite_eq_left ⟨m,h.symm⟩]; simp
  refine mem_biUnion.mpr ⟨slot j (K.choice t j),sym_slot.mpr e,?_⟩
  rw [block_slot,ite_eq_left ⟨e,rfl⟩]
  exact mem_region.mpr ⟨m,q⟩

lemma mass_sub (h : S ⊆ symbols P K c) : mass P K t c S ⊆ region P K t c :=
  biUnion_subset.mpr fun _ ha => block_sub (h ha)

lemma mass_dichotomy (l : Layout P K) (S : Finset V) (a : V) :
    block P K t c a ⊆ mass P K t c S ∨ Disjoint (mass P K t c S) (block P K t c a) := by
  by_cases m : a ∈ S
  · exact Or.inl (fun _ h => mem_biUnion.mpr ⟨_,m,h⟩)
  right
  refine disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨b,hb,k⟩ := mem_biUnion.mp h
  exact m (block_unique l k hx ▸ hb)

/-- `thm:build` A component cut condition is equivalent to displaying its local triples. -/
theorem Proof.build_iff {P : Profile} {K : Template} {c : ℕ}
    (ne : (symbols P K c).Nonempty) :
    CompatibleComponent P K c ↔ ∃ F, Forked (symbols P K c) F ∧
      ∀ a b z, LocalTriple P K c a b z → Realizes F a b z := by
  constructor
  · intro ok
    obtain ⟨F,hf,h⟩ := recursive_build ok ne Subset.rfl
    refine ⟨F,hf,?_⟩
    intro a b z m
    apply h a _ b _ z _ m
    all_goals
      obtain ⟨_,_,_,_,_,_,_,_,_,na,nb,nz,_⟩ := m
      first | exact block_mem na | exact block_mem nb | exact block_mem nz
  · rintro ⟨F,hf,h⟩
    exact nested_compatible hf.nested h

end
end CoupledClustersChallenge
