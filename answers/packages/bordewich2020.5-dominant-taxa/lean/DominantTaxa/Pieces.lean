module
public import DominantTaxa.Bound
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

def coreOK (V : Nodes) (E : Arcs) (S : Nodes) (k : ℕ) :=
  0 ∈ V ∧ (∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 < e.2) ∧
  (∀ v ∈ V, (v = 0 ∨ 0 < (parents E v).card) ∧ (parents E v).card ≤ 2 ∧
    (kids E v).card ≤ 2 ∧ (parents E v).card + (kids E v).card ≤ 3) ∧
  (∀ x ∈ S, x ∈ V ∧ (parents E x).card ≤ 1 ∧ kids E x = ∅) ∧
  (V.filter (fun v => (parents E v).card = 2)).card ≤ k

def colorOK (V : Nodes) (E : Arcs) (a b c s : ℕ) (R : Nodes) :=
  a ∈ R ∧ b ∈ R ∧ c ∉ R ∧
  ∀ v ∈ V, (v ∈ R ∧ v = s) ∨ (v ∉ R ∧ v = 0) ∨
    ∃ u ∈ parents E v, (u ∈ R ↔ v ∈ R)

instance {S : Nodes} : Decidable (coreOK V E S k) := by unfold coreOK;infer_instance
instance {R : Nodes} : Decidable (colorOK V E a b c s R) := by unfold colorOK;infer_instance

theorem colorOK.seen {R : Nodes} (h : colorOK V E a b c s R) : seen V E 0 a b c := by
  obtain ⟨a1,b1,c1,t⟩ := h
  refine ⟨s,(· ∈ R),⟨?_,?_⟩,a1,b1,c1⟩
  · intro v i p u
    rcases t v i with j|j|⟨x,l,r⟩
    · exact (u j.2).elim
    · exact (j.1 p).elim
    exact ⟨x,in_parents.mp l,r.mpr p⟩
  intro v i p u
  rcases t v i with j|j|⟨x,l,r⟩
  · exact (p j.1).elim
  · exact (u j.2).elim
  exact ⟨x,in_parents.mp l,fun g => p (r.mp g)⟩

theorem coreOK.use {S : Nodes} (h : coreOK V E S k) (u : Set.InjOn L (X : Set ℕ))
    (d : ∀ a ∈ X, L a ∈ S) : Loose V E 0 X L ∧ cap V E k := by
  obtain ⟨a,b,c,e,g⟩ := h
  refine ⟨⟨rooted_of_incoming a (fun {_ _} i => b _ i) ?_,fun i j => (c i j).2,
    u,fun i j => e _ (d _ j)⟩,?_⟩
  · intro v i j
    exact card_pos.mp ((c v i).1.resolve_left j)
  intro B s _ _ _
  exact le_trans (card_le_card (filter_subset_filter _ s)) g

def base0 : Arcs := {(0,1),(0,4),(1,2),(1,3)}
def base1 : Arcs := {(0,1),(0,2),(1,3),(2,3),(3,4),(1,5),(2,6)}
def base2 : Arcs := {(0,1),(0,2),(1,3),(2,3),(3,6),(1,4),(2,5),(4,5),(4,7),(5,8)}

set_option maxRecDepth 4000 in
theorem piece0 : coreOK (range 5) base0 {2,3,4} 0 ∧ seen (range 5) base0 0 2 3 4 :=
  ⟨by decide,(show colorOK (range 5) base0 2 3 4 1 {1,2,3} by decide).seen⟩

set_option maxRecDepth 4000 in
theorem piece1 : coreOK (range 7) base1 {4,5,6} 1 ∧ seen (range 7) base1 0 4 5 6 ∧
    seen (range 7) base1 0 4 6 5 :=
  ⟨by decide,(show colorOK (range 7) base1 4 5 6 1 {1,3,4,5} by decide).seen,
    (show colorOK (range 7) base1 4 6 5 2 {2,3,4,6} by decide).seen⟩

set_option maxRecDepth 4000 in
theorem piece2 : coreOK (range 9) base2 {6,7,8} 2 ∧ seen (range 9) base2 0 6 7 8 ∧
    seen (range 9) base2 0 6 8 7 ∧ seen (range 9) base2 0 7 8 6 :=
  ⟨by decide,(show colorOK (range 9) base2 6 7 8 1 {1,3,4,6,7} by decide).seen,
    (show colorOK (range 9) base2 6 8 7 2 {2,3,5,6,8} by decide).seen,
    (show colorOK (range 9) base2 7 8 6 4 {4,5,7,8} by decide).seen⟩

end DominantTaxa
