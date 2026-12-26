module
public import LevelTwoWern.Defs
public import LevelTwoWern.Scaffold
import LevelTwoWern.Theta
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation
open scoped Classical

namespace Parallel

private def graph : Network :=
  ⟨range 13, range 4, 12,
    {(12,10),(12,11),(10,8),(11,9),(8,4),(8,6),(9,5),(9,7),(4,0),(5,1),(6,2),(7,3)},
    {(10,11),(4,5),(6,7)}⟩

private def parent (x : ℕ) : ℕ :=
  if x < 4 then x + 4 else if x < 8 then 8 + x % 2 else if x < 10 then x + 2 else 12

private def time (x : ℕ) : ℕ :=
  if x < 4 then 4 else if x < 8 then 3 else if x < 10 then 2 else if x < 12 then 1 else 0

private lemma valid : Valid graph := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,by decide,by decide,?_,
    time,by decide,by decide⟩
  · have sep : ∀ e ∈ graph.contacts, ∀ f ∈ graph.contacts, e ≠ f →
        ¬ (Incident e f.1 ∨ Incident e f.2) := by unfold Incident; decide
    rintro e he f hf ne ⟨x,hx,hy⟩
    apply sep e he f hf ne
    rcases hy with rfl|rfl
    · exact .inl hx
    · exact .inr hx
  · have below : ∀ e ∈ graph.genetic, e.2 ≠ graph.root := by decide
    exact fun x hx => below (x,graph.root) hx rfl
  · have edges : ∀ x ∈ graph.vertices.erase graph.root, (parent x,x) ∈ graph.genetic := by
      decide
    have unique : ∀ e ∈ graph.genetic, e.1 = parent e.2 := by decide
    exact fun x hx => ⟨parent x,edges x hx,fun y hy => unique (y,x) hy⟩
  · unfold Incident
    decide

private def core : Finset ℕ := {4,5,6,7,8,9,10,11}

private def neighbors : ℕ → Finset ℕ
  | 4 => {8,5}
  | 5 => {9,4}
  | 6 => {8,7}
  | 7 => {9,6}
  | 8 => {4,6,10}
  | 9 => {5,7,11}
  | 10 => {8,11}
  | 11 => {9,10}
  | _ => ∅

private lemma live : ∀ a ∈ core, a ∈ graph.vertices.erase graph.root := by decide

private lemma adj : ∀ a ∈ core, ∀ b ∈ core, UAdj graph a b ↔ b ∈ neighbors a := by
  unfold UAdj RawAdj
  decide +kernel

private lemma inside (S : Finset ℕ) (thick : Theta.Thick graph S) : S ⊆ core := by
  have test : ∀ a ∈ graph.vertices.erase graph.root, a ∉ core →
      ∀ b ∈ graph.vertices.erase graph.root, UAdj graph a b → b = a+4 := by
    unfold UAdj RawAdj
    decide +kernel
  intro a ha
  obtain ⟨b,_,c,_,ne,p,q⟩ := thick a ha
  by_contra off
  have uniq := test a p.1 off
  exact ne ((uniq b p.2.1 p).trans (uniq c q.2.1 q).symm)

private lemma large (S : Finset ℕ) (hs : Theta.Thick graph S) (hne : S.Nonempty) :
    6 ≤ S.card := by
  have sub := inside S hs
  have pair (x a b : ℕ) (eq : neighbors x = {a,b}) (hx : x ∈ S) : a ∈ S ∧ b ∈ S := by
    obtain ⟨u,hu,v,hv,ne,p,q⟩ := hs x hx
    have l := (adj x (sub hx) u (sub hu)).mp p
    have r := (adj x (sub hx) v (sub hv)).mp q
    rw [eq] at l r
    simp only [mem_insert,mem_singleton] at l r
    grind
  have triple (x a b c : ℕ) (eq : neighbors x = {a,b,c}) (hx : x ∈ S) :
      (a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S) := by
    obtain ⟨u,hu,v,hv,ne,p,q⟩ := hs x hx
    have l := (adj x (sub hx) u (sub hu)).mp p
    have r := (adj x (sub hx) v (sub hv)).mp q
    rw [eq] at l r
    simp only [mem_insert,mem_singleton] at l r
    grind
  have p4 := pair 4 8 5 rfl
  have p5 := pair 5 9 4 rfl
  have p6 := pair 6 8 7 rfl
  have p7 := pair 7 9 6 rfl
  have p10 := pair 10 8 11 rfl
  have p11 := pair 11 9 10 rfl
  have p9 := triple 9 5 7 11 rfl
  have top : 8 ∈ S := by
    obtain ⟨x,hx⟩ := hne
    have k := sub hx
    simp only [core,mem_insert,mem_singleton] at k
    grind
  rcases triple 8 4 6 10 rfl top with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · have t : ({4,5,6,7,8,9} : Finset ℕ) ⊆ S := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      grind
    exact le_trans (by decide) (card_le_card t)
  · have t : ({4,5,8,9,10,11} : Finset ℕ) ⊆ S := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      grind
    exact le_trans (by decide) (card_le_card t)
  · have t : ({6,7,8,9,10,11} : Finset ℕ) ⊆ S := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      grind
    exact le_trans (by decide) (card_le_card t)

private lemma girth : GirthSix graph := by
  intro c hc
  have thick := Theta.thick_cycle hc
  obtain ⟨a,t,rfl,_,nodup,_⟩ := hc
  rw [← List.toFinset_card_of_nodup nodup]
  exact large _ thick ⟨a,by simp⟩

private lemma step {a b : ℕ} (t : List ℕ)
    (ok : 3 ≤ (a :: b :: t).length ∧ (a :: b :: t).Nodup ∧
      ((a :: b :: t) ++ [a]).IsChain (fun x y => x ∈ core ∧ y ∈ core ∧ y ∈ neighbors x)) :
    InCycle graph a b := by
  refine ⟨t,a,b :: t,rfl,ok.1,ok.2.1,?_⟩
  exact ok.2.2.imp fun {x y} k => (adj x k.1 y k.2.1).mpr k.2.2

private lemma reach {a b : ℕ} (ha : a ∈ core) (hb : b ∈ core) :
    ReflTransGen (InCycle graph) a b := by
  have path :
      ([8,4,5,9,11,10,8,6,7,9,11,10,8] : List ℕ).IsChain (InCycle graph) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step [5,9,11,10] (by decide), step [9,11,10,8] (by decide),
      step [11,10,8,4] (by decide), step [10,8,4,5] (by decide),
      step [8,4,5,9] (by decide), step [4,5,9,11] (by decide),
      step [7,9,11,10] (by decide), step [9,11,10,8] (by decide),
      step [11,10,8,6] (by decide), step [10,8,6,7] (by decide),
      step [8,6,7,9] (by decide), step [6,7,9,11] (by decide)⟩
  have sub : ∀ x ∈ core, x ∈ ([4,5,9,11,10,8,6,7,9,11,10,8] : List ℕ) := by decide
  have left : ReflTransGen (InCycle graph) a 8 :=
    path.backwards_cons_induction (fun x => ReflTransGen (InCycle graph) x 8) _ (b := 8)
      rfl (fun _ _ e p => p.head e) .refl a (List.mem_cons_of_mem _ (sub a ha))
  have right : ReflTransGen (InCycle graph) 8 b :=
    path.cons_induction (fun x => ReflTransGen (InCycle graph) 8 x) _
      (fun _ _ e p => p.tail e) .refl b (sub b hb)
  exact left.trans right

private lemma bound {a b : ℕ} (e : InCycle graph a b) :
    a ∈ core ∧ b ∈ core := by
  obtain ⟨t,cycle⟩ := e
  have sub := inside _ (Theta.thick_cycle cycle)
  exact ⟨sub (by simp),sub (by simp)⟩

private lemma blob_eq {a : ℕ} (ha : a ∈ core) :
    Blob graph a = core := by
  ext b
  rw [Blob,mem_filter]
  constructor
  · rintro ⟨_,p⟩
    rcases p with _|⟨_,step⟩
    · exact ha
    · exact (bound step).2
  · intro hb
    exact ⟨live _ hb,reach ha hb⟩

private lemma rank_core {a : ℕ} (ha : a ∈ core) :
    Rank graph a = 2 := by
  have eq : ((core ×ˢ core).filter fun e => e.1 < e.2 ∧ UAdj graph e.1 e.2) =
      ((core ×ˢ core).filter fun e => e.1 < e.2 ∧ e.2 ∈ neighbors e.1) := by
    apply filter_congr
    intro e mem
    obtain ⟨u,v⟩ := mem_product.mp mem
    rw [adj _ u _ v]
  unfold Rank
  dsimp only
  rw [blob_eq ha,eq]
  decide +kernel

private lemma rank_other {a : ℕ}
    (ha : a ∈ graph.vertices.erase graph.root) (off : a ∉ core) : Rank graph a = 0 := by
  have eq : Blob graph a = {a} := by
    ext b
    rw [Blob,mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,p⟩
      rcases p.cases_head with e|⟨_,step,_⟩
      · exact e.symm
      · exact (off (bound step).1).elim
    · rintro rfl
      exact ⟨ha,.refl⟩
  simp [Rank,eq]

private lemma level : ExactLevelTwo graph := by
  refine ⟨?_,8,live 8 (by decide),rank_core (by decide)⟩
  intro a ha
  by_cases mem : a ∈ core
  · exact le_of_eq (rank_core mem)
  · rw [rank_other ha mem]
    decide

private lemma repeated : ¬ SimpleSuppression graph := by
  intro h
  exact h (10,11) (by decide) (by decide)

end Parallel

theorem suppression_counterexample :
    ∃ N : Network, Valid N ∧ ExactLevelTwo N ∧ GirthSix N ∧ N.leaves.card = 4 ∧
      ¬ SimpleSuppression N := by
  exact ⟨Parallel.graph,Parallel.valid,Parallel.level,Parallel.girth,by decide,Parallel.repeated⟩

end LevelTwoWern
