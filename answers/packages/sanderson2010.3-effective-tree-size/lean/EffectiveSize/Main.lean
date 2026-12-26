module
public import EffectiveSize.Defs

@[expose] public section
namespace EffectiveSize
open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

omit [DecidableEq V] in
theorem original_embedding (x : V) : (embed x : Taxon V)=Sum.inl x := rfl

theorem card_extended (C : Finset V) : (extended C).card=C.card+3 := by
  have dis : Disjoint (C.map embed) (anchors : Finset (Taxon V)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := mem_map.mp hx
    obtain ⟨q,_,eq⟩ := mem_map.mp hy
    cases eq
  rw [extended,card_union_of_disjoint dis]
  simp [anchors]

theorem extended_good (C : Finset V) (h : Clique G C) :
    PairwiseCompatible G (extended C) := by
  intro x hx y hy ne
  rcases x with a|i <;> rcases y with b|j <;> try trivial
  have lift {v : V} (mem : Sum.inl v∈extended C) : v∈C := by
    rcases mem_union.mp mem with yes|no
    · obtain ⟨u,hu,eq⟩ := mem_map.mp yes
      change Sum.inl u=Sum.inl v at eq
      cases eq
      exact hu
    · obtain ⟨t,_,eq⟩ := mem_map.mp no
      cases eq
  exact h (lift hx) (lift hy) (fun eq=>ne (congrArg Sum.inl eq))

theorem decisive_of_good (S : Finset (Taxon V)) (h : PairwiseCompatible G S) :
    Decisive (Coverage G) S := by
  classical
  intro f noneEmpty
  choose rep chosen hue using noneEmpty
  have inj : Function.Injective rep := by
    intro i j eq
    exact (hue i).symm.trans ((congrArg f eq).trans (hue j))
  refine ⟨rep,fun i=>⟨chosen i,hue i⟩,?_⟩
  refine ⟨by simp [card_image_of_injective _ inj],Or.inl ?_⟩
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact h (chosen i) (chosen j) ne

theorem four_exact (cover : Finset (Taxon V) → Prop) (S : Finset (Taxon V)) (card : S.card=4) :
    Decisive cover S ↔ cover S := by
  classical
  have names {f : Taxon V → Fin 4} {rep : Fin 4 → Taxon V}
      (h : ∀ i, rep i∈S ∧ f (rep i)=i) : univ.image rep=S := by
    have inj : Function.Injective rep := by
      intro i j eq
      exact (h i).2.symm.trans ((congrArg f eq).trans (h j).2)
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (h i).1
    · simp [card,card_image_of_injective _ inj]
  constructor
  · intro h
    let p : S ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using card)
    let f (x : Taxon V) : Fin 4 := if hx : x∈S then p ⟨x,hx⟩ else 0
    have seen (i : Fin 4) : ∃ x∈S, f x=i := by
      exact ⟨p.symm i,(p.symm i).property,by simp [f,(p.symm i).property]⟩
    obtain ⟨rep,hrep,covered⟩ := h f seen
    exact names hrep ▸ covered
  · intro h f seen
    choose rep inside round using seen
    have rules (i) : rep i∈S ∧ f (rep i)=i := ⟨inside i,round i⟩
    exact ⟨rep,rules,by rw [names rules];exact h⟩

theorem contradiction_color (S : Finset (Taxon V)) (large : 5≤S.card) {a b : V}
    (ma : Sum.inl a∈S) (mb : Sum.inl b∈S) (ab : a≠b) (not_adj : ¬G.Adj a b) :
    ¬Decisive (Coverage G) S := by
  classical
  let x : Taxon V := .inl a
  let y : Taxon V := .inl b
  let k : Taxon V := .inr 0
  let l : Taxon V := .inr 1
  have outside : ∃ z∈S, z∉({x,y,k,l}:Finset (Taxon V)) := by
    by_contra! all
    have n := card_le_card (show S⊆{x,y,k,l} from all)
    simp [x,y,k,l,ab,Finset.card_insert_of_notMem] at n
    omega
  obtain ⟨z,mz,neZ⟩ := outside
  have neX : x≠y := by simpa [x,y] using ab
  have eqs : z≠x ∧ z≠y ∧ z≠k ∧ z≠l := by
    simpa only [mem_insert,mem_singleton,not_or] using neZ
  have other : ∃ w∈S, w∉({x,y,z}:Finset (Taxon V)) := by
    by_contra! all
    have n := card_le_card (show S⊆{x,y,z} from all)
    simp [neX,eqs.1.symm,eqs.2.1.symm,Finset.card_insert_of_notMem] at n
    omega
  obtain ⟨w,mw,wNe⟩ := other
  have wEq : w≠x ∧ w≠y ∧ w≠z := by simpa only [mem_insert,mem_singleton,not_or] using wNe
  let f (v : Taxon V) : Fin 4 := if v=x then 0 else if v=y then 1 else if v=z then 2 else 3
  have onto : ∀ i, ∃ u∈S, f u=i := by
    intro i
    fin_cases i
    · exact ⟨x,ma,by simp [f]⟩
    · exact ⟨y,mb,by simp [f,neX.symm]⟩
    · exact ⟨z,mz,by simp [f,eqs.1,eqs.2.1]⟩
    · exact ⟨w,mw,by simp [f,wEq.1,wEq.2.1,wEq.2.2]⟩
  intro decisive
  obtain ⟨rep,rules,_,good|⟨c,d,repairEq⟩⟩ := decisive f onto
  have hx : rep 0=x := by
    have h := (rules 0).2
    unfold f at h
    split at h
    · assumption
    · split at h
      · norm_num at h
      · split at h <;> norm_num at h
  have hy : rep 1=y := by
    have h := (rules 1).2
    unfold f at h
    split at h
    · norm_num at h
    · split at h
      · assumption
      · split at h <;> norm_num at h
  · have mx : x∈univ.image rep := mem_image.mpr ⟨0,mem_univ _,hx⟩
    have my : y∈univ.image rep := mem_image.mpr ⟨1,mem_univ _,hy⟩
    exact not_adj (good mx my neX)
  · have ca : k∈univ.image rep := by rw [repairEq]; simp [k,repair]
    have cb : l∈univ.image rep := by rw [repairEq]; simp [l,repair]
    obtain ⟨i,_,hi⟩ := mem_image.mp ca
    obtain ⟨j,_,hj⟩ := mem_image.mp cb
    have fk : f k=3 := by simp [f,k,x,y,eqs.2.2.1.symm]
    have fl : f l=3 := by simp [f,l,x,y,eqs.2.2.2.symm]
    have ik : (3:Fin 4)=i := fk.symm.trans ((congrArg f hi).symm.trans (rules i).2)
    have jl : (3:Fin 4)=j := fl.symm.trans ((congrArg f hj).symm.trans (rules j).2)
    have same : k=l := by rw [←hi,←hj,←ik,←jl]
    exact (show k≠l by simp [k,l]) same

theorem large_decisive_iff (S : Finset (Taxon V)) (hn : 5≤S.card) :
    Decisive (Coverage G) S ↔ PairwiseCompatible G S := by
  refine ⟨?_,decisive_of_good G S⟩
  intro dec x hx y hy ne
  rcases x with a|i <;> rcases y with b|j <;> try trivial
  apply Classical.byContradiction
  intro no
  exact contradiction_color G S hn hx hy (fun eq=>ne (congrArg Sum.inl eq)) no dec

theorem lifted_mem (C : Finset V) (x : V) : (Sum.inl x : Taxon V)∈extended C ↔ x∈C := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨u,hu,eq⟩ := mem_map.mp h
      change (Sum.inl u:Taxon V)=Sum.inl x at eq
      cases eq
      exact hu
    · obtain ⟨i,_,eq⟩ := mem_map.mp h
      cases eq
  · intro hx
    exact mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩)

theorem anchor_mem (C : Finset V) (i : Fin 3) : (Sum.inr i : Taxon V)∈extended C :=
  mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

theorem extend_clique (C : Finset V) (h : Clique G C) :
    (extended C).card=C.card+3 ∧ Decisive (Coverage G) (extended C) :=
  ⟨card_extended C,decisive_of_good G _ (extended_good G C h)⟩

theorem subset_extended [Fintype V] (S : Finset (Taxon V)) : S⊆extended (original S) := by
  rintro (x|i) hx
  · exact (lifted_mem _ _).mpr (by simpa [original] using hx)
  · exact anchor_mem _ _

theorem project_good [Fintype V] (S : Finset (Taxon V)) (good : PairwiseCompatible G S) :
    Clique G (original S) := by
  intro x hx y hy ne
  have xx : (Sum.inl x:Taxon V)∈S := by simpa [original] using hx
  have yy : (Sum.inl y:Taxon V)∈S := by simpa [original] using hy
  exact good xx yy (fun e=>ne (Sum.inl.inj e))

omit [DecidableEq V] in
theorem singleton_clique (x : V) : Clique G ({x} : Finset V) := by simp [Clique]

/-- The pair-coverage promise is enforced by the two fixed anchors.
A pair of original vertices occurs in its tagged exceptional quartet. -/
theorem full_pair_coverage [Nonempty V] : PairsCovered (Coverage G) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  intro x y ne
  rcases x with a|i <;> rcases y with b|j
  · have ab : a≠b := fun eq=>ne (congrArg Sum.inl eq)
    refine ⟨repair a b,⟨?_,Or.inr ⟨a,b,rfl⟩⟩,by simp [repair],by simp [repair]⟩
    have kn : (0:Fin 3)≠1 := by decide
    have c0 : (Sum.inr (0:Fin 3):Taxon V) ∉ ({Sum.inr 1}:Finset (Taxon V)) := by simp
    have c1 : (Sum.inl b:Taxon V) ∉ ({Sum.inr (0:Fin 3),Sum.inr 1}:Finset (Taxon V)) := by simp
    have c2 : (Sum.inl a:Taxon V) ∉
        ({Sum.inl b,Sum.inr (0:Fin 3),Sum.inr 1}:Finset (Taxon V)) := by simp [ab]
    unfold repair
    rw [card_insert_of_notMem c2,card_insert_of_notMem c1,card_insert_of_notMem c0,card_singleton]
  · refine ⟨extended {a},⟨by simp [card_extended],Or.inl (extended_good G _ (singleton_clique G a))⟩,?_,?_⟩
    · exact (lifted_mem _ _).mpr (mem_singleton_self _)
    · exact anchor_mem _ _
  · refine ⟨extended {b},⟨by simp [card_extended],Or.inl (extended_good G _ (singleton_clique G b))⟩,?_,?_⟩
    · exact anchor_mem _ _
    · exact (lifted_mem _ _).mpr (mem_singleton_self _)
  · exact ⟨extended {v},⟨by simp [card_extended],Or.inl (extended_good G _ (singleton_clique G v))⟩,
      anchor_mem _ _,anchor_mem _ _⟩

/-- The third anchor allows the original graph to be read uniquely. -/
theorem read_edge (x y : V) (ne : x≠y) : Coverage G (readQuartet x y) ↔ G.Adj x y := by
  classical
  have h12 : (1:Fin 3)≠2 := by decide
  have h01 : (0:Fin 3)≠1 := by decide
  have h02 : (0:Fin 3)≠2 := by decide
  have notA : (Sum.inr (1:Fin 3):Taxon V)∉({Sum.inr 2}:Finset _) := by simp [h12]
  have notY : (Sum.inl y:Taxon V)∉({Sum.inr (1:Fin 3),Sum.inr 2}:Finset _) := by simp
  have notX : (Sum.inl x:Taxon V)∉({Sum.inl y,Sum.inr (1:Fin 3),Sum.inr 2}:Finset _) := by
    simp [ne]
  have card : (readQuartet x y).card=4 := by
    unfold readQuartet
    rw [card_insert_of_notMem notX,card_insert_of_notMem notY,card_insert_of_notMem notA,card_singleton]
  constructor
  · rintro ⟨_,good | ⟨a,b,eq⟩⟩
    · exact good (by simp [readQuartet]) (by simp [readQuartet])
        (fun e : (Sum.inl x:Taxon V)=Sum.inl y=>ne (Sum.inl.inj e))
    · have hole : (Sum.inr (0:Fin 3):Taxon V)∉readQuartet x y := by
        simp [readQuartet,h01,h02]
      rw [eq] at hole
      exact False.elim (hole (by simp [repair]))
  · intro adj
    refine ⟨card,Or.inl ?_⟩
    have cl : Clique G ({x,y}:Finset V) := by
      intro a ha b hb diff
      have va : a=x ∨ a=y := by simpa using ha
      have vb : b=x ∨ b=y := by simpa using hb
      rcases va with rfl|rfl <;> rcases vb with rfl|rfl
      · exact False.elim (diff rfl)
      · exact adj
      · exact adj.symm
      · exact False.elim (diff rfl)
    apply (extended_good G _ cl).mono
    intro z hz
    change z∈readQuartet x y at hz
    change z∈extended ({x,y}:Finset V)
    simp only [readQuartet,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact (lifted_mem _ _).mpr (by simp)
    · exact (lifted_mem _ _).mpr (by simp)
    · exact anchor_mem _ _
    · exact anchor_mem _ _

theorem extract_clique [Fintype V] [Nonempty V] (S : Finset (Taxon V))
    (d : Decisive (Coverage G) S) : ∃ C : Finset V, Clique G C ∧ S.card≤C.card+3 := by
  by_cases big : 5≤S.card
  · refine ⟨original S,project_good G S ((large_decisive_iff G S big).mp d),?_⟩
    simpa only [card_extended] using card_le_card (subset_extended S)
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨{v},singleton_clique G v,by simp; omega⟩

theorem extract_ratio [Fintype V] [Nonempty V] (S : Finset (Taxon V))
    (d : Decisive (Coverage G) S) :
    ∃ C : Finset V, Clique G C ∧ S.card≤C.card+3 ∧ S.card≤4*C.card := by
  obtain ⟨C,h,size⟩ := extract_clique G S d
  by_cases small : C.card=0
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨{v},singleton_clique G v,by simp;omega,by simp;omega⟩
  · exact ⟨C,h,size,by omega⟩

theorem threshold [Fintype V] [Nonempty V] (k : ℕ) :
    (∃ C : Finset V, Clique G C ∧ k≤C.card) ↔
    (∃ S : Finset (Taxon V), Decisive (Coverage G) S ∧ k+3≤S.card) := by
  constructor
  · rintro ⟨C,h,n⟩
    obtain ⟨sz,ok⟩ := extend_clique G C h
    exact ⟨_,ok,by omega⟩
  · rintro ⟨S,d,sz⟩
    obtain ⟨C,h,n⟩ := extract_clique G S d
    exact ⟨C,h,by omega⟩

/-- Exact preservation of optimal values and complete pairwise sampling. -/
theorem exact_value [Fintype V] [Nonempty V] (omegaG : ℕ)
    (optimal : IsGreatest {k : ℕ | ∃ C : Finset V, Clique G C ∧ C.card=k} omegaG) :
    IsGreatest {s : ℕ | ∃ S : Finset (Taxon V), Decisive (Coverage G) S ∧ S.card=s}
      (omegaG+3) ∧ PairsCovered (Coverage G) := by
  refine ⟨⟨?_,?_⟩,full_pair_coverage G⟩
  · obtain ⟨C,isClique,sizeC⟩ := optimal.1
    exact ⟨extended C,(extend_clique G C isClique).2,by simp [card_extended,sizeC]⟩
  · rintro s ⟨S,d,rfl⟩
    obtain ⟨C,cl,bound⟩ := extract_clique G S d
    exact bound.trans (Nat.add_le_add_right (optimal.2 ⟨C,cl,rfl⟩) 3)

theorem all_largest [Fintype V] [Nonempty V] (omegaG : ℕ) (big : 2≤omegaG)
    (optimal : IsGreatest {k : ℕ | ∃ C : Finset V, Clique G C ∧ C.card=k} omegaG)
    (S : Finset (Taxon V)) :
    (Decisive (Coverage G) S ∧ S.card=omegaG+3) ↔
    ∃ C : Finset V, Clique G C ∧ C.card=omegaG ∧ S=extended C := by
  constructor
  · rintro ⟨d,sz⟩
    have cl := project_good G S ((large_decisive_iff G S (by omega)).mp d)
    have inc := subset_extended S
    have card := card_le_card inc
    rw [card_extended,sz] at card
    have upper : (original S).card≤omegaG := optimal.2 ⟨_,cl,rfl⟩
    have eq : (original S).card=omegaG := by omega
    refine ⟨original S,cl,eq,?_⟩
    apply eq_of_subset_of_card_le inc
    simp [card_extended,eq,sz]
  · rintro ⟨C,cl,sz,rfl⟩
    exact ⟨(extend_clique G C cl).2,by simp [card_extended,sz]⟩

end EffectiveSize
