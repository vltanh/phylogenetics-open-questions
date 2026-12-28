module
public import DominantTaxa.Three
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {n : ℕ}

def spine (n : ℕ) : Arcs :=
  insert (0,n) (((range n).image (fun i => (i,i+1))) ∪
    (range n).image (fun i => (i+1,n+1+i)))

def spineLabel (n x : ℕ) := n+1+x

theorem spine_arc : (a,b) ∈ spine n ↔
    (a = 0 ∧ b = n) ∨ (a < n ∧ b = a+1) ∨ (0 < a ∧ a ≤ n ∧ b = n+a) := by
  simp only [spine,mem_insert,mem_union,mem_image,mem_range,Prod.mk.injEq]
  constructor
  · rintro (m|⟨i,j,u,v⟩|⟨i,j,u,v⟩)
    · exact .inl m
    · exact .inr (.inl (by omega))
    exact .inr (.inr (by omega))
  rintro (m|⟨i,j⟩|⟨i,j,l⟩)
  · exact .inl m
  · exact .inr (.inl ⟨a,i,rfl,j.symm⟩)
  exact .inr (.inr ⟨a-1,by omega,by omega,by omega⟩)

theorem spine_parent (a : ℕ) :
    (parents (spine n) a).card ≤ 2 ∧ (a ≠ n → (parents (spine n) a).card ≤ 1) := by
  have sub : parents (spine n) a ⊆ {0,if a ≤ n then a-1 else a-n} := by
    intro i j
    simp only [mem_insert,mem_singleton]
    rw [in_parents,spine_arc] at j
    split <;> omega
  have u := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at u
  refine ⟨u,fun h => card_le_one.mpr ?_⟩
  intro x i y j
  rw [in_parents,spine_arc] at i j
  omega

theorem spine_kids (a : ℕ) :
    (kids (spine n) a).card ≤ 2 ∧ (a = n → (kids (spine n) a).card ≤ 1) := by
  have sub : kids (spine n) a ⊆ {a+1,n+a} := by
    intro i j
    simp only [mem_insert,mem_singleton]
    rw [in_kids,spine_arc] at j
    omega
  have u := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at u
  refine ⟨u,fun h => card_le_one.mpr ?_⟩
  intro x i y j
  rw [in_kids,spine_arc] at i j
  omega

theorem spine_core (l : 3 ≤ n) :
    coreOK (range (2*n+1)) (spine n) ((range n).image (spineLabel n)) 1 := by
  refine ⟨mem_range.mpr (by omega),?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩ i
    rw [spine_arc] at i
    simp only [mem_range]
    omega
  · intro a i
    rw [mem_range] at i
    have p := spine_parent (n := n) a
    have q := spine_kids (n := n) a
    refine ⟨?_,p.1,q.1,by omega⟩
    by_cases h : a = 0
    · exact .inl h
    right
    apply card_pos.mpr
    by_cases u : a ≤ n
    · exact ⟨a-1,by rw [in_parents,spine_arc];omega⟩
    exact ⟨a-n,by rw [in_parents,spine_arc];omega⟩
  · intro x i
    obtain ⟨a,j,rfl⟩ := mem_image.mp i
    rw [mem_range] at j
    unfold spineLabel
    refine ⟨mem_range.mpr (by omega),(spine_parent _).2 (by omega),?_⟩
    apply eq_empty_of_forall_notMem
    intro b e
    rw [in_kids,spine_arc] at e
    omega
  have g (x) (y : (parents (spine n) x).card = 2) : x = n := by
    have := (spine_parent (n := n) x).2
    omega
  apply card_le_one.mpr
  intro x i y j
  exact (g _ (mem_filter.mp i).2).trans (g _ (mem_filter.mp j).2).symm

end DominantTaxa
