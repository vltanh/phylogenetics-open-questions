module
public import DominantTaxa.Defs
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

@[simp] theorem in_parents : a ∈ parents E b ↔ (a,b) ∈ E := by
  simp [parents]
@[simp] theorem in_kids : b ∈ kids E a ↔ (a,b) ∈ E := by
  simp [kids]

structure Rooted (V : Nodes) (E : Arcs) (r : ℕ) : Prop where
  root : r ∈ V
  top : ∀ {a b}, (a,b) ∈ E → a ∈ V ∧ b ∈ V ∧ a < b
  initial : parents E r = ∅
  incoming : ∀ x ∈ V, x ≠ r → (parents E x).Nonempty

structure Loose (V : Nodes) (E : Arcs) (r : ℕ) (X : Nodes) (L : ℕ → ℕ) : Prop
    extends Rooted V E r where
  deg : ∀ x ∈ V, (parents E x).card ≤ 2 ∧ (kids E x).card ≤ 2 ∧
    (parents E x).card + (kids E x).card ≤ 3
  inject : Set.InjOn L (X : Set ℕ)
  sinks : ∀ i ∈ X, L i ∈ V ∧ (parents E (L i)).card ≤ 1 ∧ kids E (L i) = ∅

def cap (V : Nodes) (E : Arcs) (k : ℕ) :=
  ∀ B ⊆ V, 3 ≤ B.card → connectedOn E B →
    (∀ x ∈ B, connectedOn E (B.erase x)) →
    (B.filter (fun v => (parents E v).card = 2)).card ≤ k

def flows (V : Nodes) (E : Arcs) (s : ℕ) (H : ℕ → Prop) :=
  ∀ v ∈ V, H v → v ≠ s → ∃ u, (u,v) ∈ E ∧ H u

def paints (V : Nodes) (E : Arcs) (r s : ℕ) (H : ℕ → Prop) :=
  flows V E s H ∧ flows V E r (fun v => ¬H v)

def seen (V : Nodes) (E : Arcs) (r a b c : ℕ) :=
  ∃ s H, paints V E r s H ∧ H a ∧ H b ∧ ¬H c

def realizes (V : Nodes) (E : Arcs) (r : ℕ) (X : Nodes) (L : ℕ → ℕ) (P : Table) :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, P a b c → seen V E r (L a) (L b) (L c)

def model (k : ℕ) (P : Table) (X : Nodes) :=
  ∃ V E r L, Loose V E r X L ∧ cap V E k ∧ realizes V E r X L P

theorem Rooted.prev (t : Rooted V E r) (h : x ∈ V) (n : x ≠ r) :
    ∃ a, (a,x) ∈ E := by
  obtain ⟨a,i⟩ := t.incoming x h n
  exact ⟨a,in_parents.mp i⟩

theorem Rooted.not_root (t : Rooted V E r) (h : (x,y) ∈ E) : y ≠ r := by
  intro e
  have u := in_parents.mpr h
  rw [e,t.initial] at u
  simp at u

theorem Rooted.first (t : Rooted V E r) (h : x ∈ V) : r ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases v : x = r
    · exact v.ge
    obtain ⟨a,i⟩ := t.prev h v
    obtain ⟨p,_,q⟩ := t.top i
    exact (ih a q p).trans q.le

theorem flows.start (p : flows V E s H) (t : Rooted V E r)
    (h : x ∈ V) (m : H x) : s ∈ V ∧ H s ∧ s ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases v : x = s
    · subst x
      exact ⟨h,m,le_rfl⟩
    obtain ⟨a,i,b⟩ := p x h m v
    obtain ⟨l,_,q⟩ := t.top i
    obtain ⟨y,z,e⟩ := ih a q l b
    exact ⟨y,z,e.trans q.le⟩

theorem paints.outside (p : paints V E r s H) (t : Rooted V E r)
    (h : c ∈ V) (m : ¬H c) : ¬H r := (p.2.start t h m).2.1

theorem Network.loose (N : Network X) : Loose N.verts N.arcs N.root X N.lab := by
  have g (i) (m : i ∈ N.verts) (h : i ≠ N.root) :
      (parents N.arcs i).card = 1 ∧ (kids N.arcs i).card ≤ 2 ∨
      (parents N.arcs i).card = 2 ∧ (kids N.arcs i).card = 1 := by
    by_cases z : i ∈ X.image N.lab
    · obtain ⟨x,y,rfl⟩ := mem_image.mp z
      have := N.leaf_degree x y
      omega
    have := N.internal_degree i m h z
    omega
  refine ⟨⟨N.root_mem,fun {_ _} e => N.endpoints _ e,card_eq_zero.mp N.root_degree.1,?_⟩,?_,
    N.label_inj,?_⟩
  · intro i m h
    have := g i m h
    exact card_pos.mp (by omega)
  · intro i m
    by_cases v : i = N.root
    · subst i
      have := N.root_degree
      omega
    have := g i m v
    omega
  intro i j
  have a := N.leaf_degree i j
  exact ⟨a.1,a.2.1.le,card_eq_zero.mp a.2.2⟩

end DominantTaxa
