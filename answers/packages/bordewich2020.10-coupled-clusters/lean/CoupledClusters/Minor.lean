module

public import CoupledClusters.Width

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

def shadow (B : Bags) (i : ℕ) :=
  Relation.ReflTransGen (fun p q => p < q ∧ B.parent q = p) i

lemma shadow_le {B : Bags} {i j : ℕ} (h : shadow B i j) : i ≤ j := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact le_trans ih h.1.le

lemma occurrence {B : Bags} {i : ℕ} {u : V}
    (ord : ∀ j < B.count, 0 < j → B.parent j < j)
    (ri : ∀ j < B.count, ∀ k < j, B.bag j ∩ B.bag k ⊆ B.bag (B.parent j))
    (absent : u ∉ B.bag (B.parent i)) :
    ∀ j < B.count, ∀ k < B.count, u ∈ B.bag j → u ∈ B.bag k →
      (shadow B i j ↔ shadow B i k) := by
  have step {j k : ℕ} (hj : j < B.count) (lt : k < j) (a : u ∈ B.bag j)
      (b : u ∈ B.bag k) :
      B.parent j < j ∧ u ∈ B.bag (B.parent j) ∧
      (shadow B i j ↔ shadow B i (B.parent j)) := by
    have m := ri j hj k lt (mem_inter.mpr ⟨a,b⟩)
    have p := ord j hj (Nat.zero_lt_of_lt lt)
    refine ⟨p,m,?_,fun h => h.tail ⟨p,rfl⟩⟩
    intro h
    rcases h.cases_tail with rfl|⟨v,hv,e⟩
    · exact (absent m).elim
    exact e.2.symm ▸ hv
  suffices ∀ d : ℕ, ∀ j < B.count, ∀ k < B.count, j + k < d →
      u ∈ B.bag j → u ∈ B.bag k → (shadow B i j ↔ shadow B i k) by
    exact fun j hj k hk => this (j+k+1) j hj k hk (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro j hj k hk h a b
    rcases Nat.lt_trichotomy j k with lt|rfl|lt
    · obtain ⟨p,m,e⟩ := step hk lt b a
      exact (ih j hj _ (lt_trans p hk) (by omega) a m).trans e.symm
    · rfl
    · obtain ⟨p,m,e⟩ := step hj lt a b
      exact e.trans (ih _ (lt_trans p hj) k hk (by omega) m b)

lemma width_minor {U Z : Finset V} {E F : Finset Arc} {w : ℕ} (width : WidthAtMost U E w)
    (R : V → V → Prop) (unique : ∀ {x v u}, R x v → R x u → v = u)
    (cover : ∀ z ∈ Z, ∃ u ∈ U, R u z)
    (lift : ∀ e ∈ F, e.1 ∈ Z ∧ e.2 ∈ Z ∧ ∃ a ∈ E, R a.1 e.1 ∧ R a.2 e.2)
    (connected : ∀ z ∈ Z, ∀ P : V → Prop,
      (∀ a ∈ E, R a.1 z → R a.2 z → (P a.1 ↔ P a.2)) →
      ∀ u v, R u z → R v z → (P u ↔ P v)) : WidthAtMost Z F w := by
  obtain ⟨B,pos,ord,bags,verts,edges,ri⟩ := width
  let bag := fun i => Z.filter (fun z => ∃ u ∈ B.bag i, R u z)
  refine ⟨{B with bag := bag},pos,ord,?_,?_,?_,?_⟩
  · intro i hi
    refine ⟨filter_subset _ _,le_trans ?_ (bags i hi).2⟩
    have sel : ∀ z ∈ bag i, ∃ u ∈ B.bag i, R u z := fun _ h => (mem_filter.mp h).2
    let f (z : V) := if h : z ∈ bag i then (sel z h).choose else z
    have hf {z} (h : z ∈ bag i) : f z ∈ B.bag i ∧ R (f z) z := by
      simpa only [f,h,↓reduceDIte] using (sel z h).choose_spec
    refine card_le_card_of_injOn f (fun _ h => (hf h).1) ?_
    intro a ha b hb eq
    exact unique (hf ha).2 (eq.symm ▸ (hf hb).2)
  · intro z hz
    obtain ⟨v,hv,hr⟩ := cover z hz
    obtain ⟨i,hi,h⟩ := verts v hv
    exact ⟨i,hi,mem_filter.mpr ⟨hz,v,h,hr⟩⟩
  · intro e he
    obtain ⟨hx,hy,a,ha,rx,ry⟩ := lift e he
    obtain ⟨i,hi,x,y⟩ := edges a ha
    exact ⟨i,hi,mem_filter.mpr ⟨hx,_,x,rx⟩,mem_filter.mpr ⟨hy,_,y,ry⟩⟩
  · intro i hi j hj z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    change z ∈ bag i at a
    change z ∈ bag j at b
    obtain ⟨mz,u,hu,ru⟩ := mem_filter.mp a
    obtain ⟨v,hv,rv⟩ := (mem_filter.mp b).2
    refine mem_filter.mpr ⟨mz,?_⟩
    by_contra none
    let P := fun x => ∃ k < B.count, x ∈ B.bag k ∧ shadow B i k
    have cut {x k} (hx : R x z) (hk : k < B.count) (h : x ∈ B.bag k) : P x ↔ shadow B i k := by
      refine ⟨?_, fun hs => ⟨k,hk,h,hs⟩⟩
      rintro ⟨l,hl,m,t⟩
      exact (occurrence ord ri (fun y => none ⟨x,y,hx⟩) l hl k hk m h).mp t
    have same : P u ↔ P v := by
      refine connected z mz P ?_ u v ru rv
      intro e he re rf
      obtain ⟨k,hk,x,y⟩ := edges e he
      exact (cut re hk x).trans (cut rf hk y).symm
    exact (not_le_of_gt hj) (shadow_le
      ((cut rv (lt_trans hj hi) hv).mp (same.mp ⟨i,hi,hu,.refl⟩)))

end
end CoupledClustersChallenge
