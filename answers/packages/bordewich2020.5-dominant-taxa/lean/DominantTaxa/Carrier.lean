module
public import DominantTaxa.Factors
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {O : Nodes} {J : ℕ → Prop}

def directed (E : Arcs) := ∀ a b, (a,b) ∈ E → a < b

def runTo (V : Nodes) (E : Arcs) (s : ℕ) (H : ℕ → Prop) :=
  ∀ a ∈ V, H a → a ≠ s → ∃ b ∈ V, (b,a) ∈ E ∧ H b

def source (V : Nodes) (E : Arcs) (r : ℕ) := r ∈ V ∧ runTo V E r (fun _ => True)

def cutColor (V : Nodes) (E : Arcs) (r s : ℕ) (H : ℕ → Prop) :=
  runTo V E s H ∧ runTo V E r (fun x => ¬H x)

structure carrier (V : Nodes) (E : Arcs) (r : ℕ) (X O : Nodes) (L : ℕ → ℕ) : Prop where
  origin : source V E r
  present : ∀ i ∈ X, L i ∈ V
  showOut : ∀ z ∈ O, ∃ s H, cutColor V E r s H ∧ ∀ i ∈ X, H (L i) ↔ i ≠ z

theorem runTo.start (p : runTo V E s H) (t : directed E)
    (i : x ∈ V) (a : H x) : s ∈ V ∧ H s ∧ s ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases n : x = s
    · subst x
      exact ⟨i,a,le_rfl⟩
    obtain ⟨y,j,e,h⟩ := p _ i a n
    have u := t _ _ e
    have d := ih y u j h
    exact ⟨d.1,d.2.1,d.2.2.trans u.le⟩

theorem runTo.mark (_p : runTo V E s H) (t : directed E) (i : x ∈ V) (m : H x)
    (step : ∀ a ∈ V, H a → a ≠ s → ∃ b ∈ V, (b,a) ∈ E ∧ H b ∧ (J b ↔ J a)) :
    J s ↔ J x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases n : x = s
    · rw [n]
    obtain ⟨y,j,e,h,f⟩ := step _ i m n
    exact (ih y (t _ _ e) j h).trans f

theorem source.conn (p : source V E r) (t : directed E) : connectedOn E V := by
  apply connected_iff.mpr
  intro H f
  have y (x) (i : x ∈ V) : H r ↔ H x := by
    apply p.2.mark t i trivial
    intro a j _ u
    obtain ⟨b,m,e,_⟩ := p.2 _ j trivial u
    exact ⟨b,m,e,trivial,f b m a j e⟩
  exact fun _ i _ j => (y _ i).symm.trans (y _ j)

theorem carriers (h : Dense P X) (n : X.card = 3)
    (p : Loose V E r X L) (g : realizes V E r X L P) :
    carrier V E r X (outgroups P X) L := by
  have lift {s H} (v : flows V E s H) : runTo V E s H := by
    intro a i l y
    obtain ⟨b,j,t⟩ := v a i l y
    exact ⟨b,(p.top j).1,j,t⟩
  refine ⟨⟨p.root,?_⟩,fun i j => (p.sinks i j).1,?_⟩
  · intro a i _ j
    obtain ⟨b,v⟩ := p.toRooted.prev i j
    exact ⟨b,(p.top v).1,v,trivial⟩
  intro z j
  obtain ⟨c,a,i,b,l,o⟩ := mem_filter.mp j
  obtain ⟨s,H,t,A,B,C⟩ := g a i b l z c o
  obtain ⟨x,y,w⟩ := h.2.1 _ i _ l _ c o
  have e : ({a,b,z} : Nodes) = X := by
    refine eq_of_subset_of_card_le ?_ ?_
    · exact insert_subset i (insert_subset l (singleton_subset_iff.mpr c))
    simp [n,x,y,w]
  refine ⟨s,H,⟨lift t.1,lift t.2⟩,?_⟩
  intro v m
  rw [← e] at m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact iff_of_true A y
  · exact iff_of_true B w
  exact iff_of_false C (fun e => e rfl)

end DominantTaxa
