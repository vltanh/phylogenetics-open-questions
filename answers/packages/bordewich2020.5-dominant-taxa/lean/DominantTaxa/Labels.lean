module
public import DominantTaxa.Pieces
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {O : Nodes} {i j l : ℕ}

def assign (x y i j l a : ℕ) := if a = x then i else if a = y then j else l

theorem seen.swap (p : seen V E r a b c) : seen V E r b a c := by
  obtain ⟨s,H,t,u,v,w⟩ := p
  exact ⟨s,H,t,v,u,w⟩

theorem use_piece (h : Dense P X) (A : X = {x,y,z}) (m : x ≠ y) (n : x ≠ z) (o : y ≠ z)
    (p : i ≠ j) (q : i ≠ l) (g : j ≠ l)
    (core : coreOK V E {i,j,l} k) (z1 : seen V E 0 i j l)
    (y1 : y ∈ outgroups P X → seen V E 0 i l j)
    (x1 : x ∈ outgroups P X → seen V E 0 j l i) : feasible k P X := by
  let f := assign x y i j l
  have vals (a) (u : a ∈ X) : a = x ∨ a = y ∨ a = z := by
    simpa only [A,mem_insert,mem_singleton] using u
  have v : f x = i := by simp [f,assign]
  have w : f y = j := by simp [f,assign,m.symm]
  have t : f z = l := by simp [f,assign,n.symm,o.symm]
  have inj : Set.InjOn f (X : Set ℕ) := by
    intro a u b d e
    rcases vals a u with rfl|rfl|rfl <;> rcases vals b d with rfl|rfl|rfl <;>
      first | rfl | (simp only [v,w,t] at e; omega)
  obtain ⟨b0,c0⟩ := core.use inj (by
    intro a u
    rcases vals a u with rfl|rfl|rfl <;> simp [v,w,t])
  apply model.feasible
  refine ⟨_,_,_,_,b0,c0,?_⟩
  intro a u b d c e f'
  obtain ⟨ab,ac,bc⟩ := h.2.1 _ u _ d _ e f'
  have mem : c ∈ outgroups P X := mem_filter.mpr ⟨e,a,u,b,d,f'⟩
  have az := vals a u
  have bz := vals b d
  have cz := vals c e
  rcases az with rfl|rfl|rfl <;> rcases bz with rfl|rfl|rfl <;>
    rcases cz with rfl|rfl|rfl <;> first | contradiction |
      (simp only [v,w,t];first | exact z1 | exact z1.swap | exact x1 mem | exact (x1 mem).swap | exact y1 mem | exact (y1 mem).swap)

theorem arrange (n : X.card = 3) (_u : O ⊆ X) (h : O.card ≤ k+1) :
    ∃ x y z, X = {x,y,z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (x ∈ O → 2 ≤ k) ∧ (y ∈ O → 1 ≤ k) := by
  have a : ∃ x ∈ X, x ∈ O → 2 ≤ k := by
    by_cases p : X ⊆ O
    · have := card_le_card p
      obtain ⟨x,i⟩ := card_pos.mp (show 0 < X.card by omega)
      exact ⟨x,i,by omega⟩
    obtain ⟨x,i,j⟩ := not_subset.mp p
    exact ⟨x,i,fun y => (j y).elim⟩
  obtain ⟨x,l,m⟩ := a
  have z := card_erase_add_one l
  have b : ∃ y ∈ X.erase x, y ∈ O → 1 ≤ k := by
    by_cases p : X.erase x ⊆ O
    · have := card_le_card p
      obtain ⟨y,i⟩ := card_pos.mp (show 0 < (X.erase x).card by omega)
      exact ⟨y,i,by omega⟩
    obtain ⟨y,i,j⟩ := not_subset.mp p
    exact ⟨y,i,fun w => (j w).elim⟩
  obtain ⟨y,i,k⟩ := b
  obtain ⟨f,j⟩ := mem_erase.mp i
  obtain ⟨w,t,p,q⟩ := other_label n.ge x y
  refine ⟨x,y,w,?_,f.symm,p.symm,q.symm,m,k⟩
  symm
  refine eq_of_subset_of_card_le (insert_subset l (insert_subset j (singleton_subset_iff.mpr t))) ?_
  simp [n,f.symm,p.symm,q.symm]

end DominantTaxa
