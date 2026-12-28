module
public import DominantTaxa.Carrier
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {O : Nodes} {J : ℕ → Prop} {d e f : ℕ}

def compatible (V : Nodes) (E : Arcs) (r s z : ℕ) (H : ℕ → Prop) (y : ℕ) :=
  z ∈ V → z ≠ r → z ≠ s → (y ∈ V ∧ (y,z) ∈ E ∧ (H y ↔ H z))

theorem cutColor.parent (p : cutColor V E r s H) (i : z ∈ V) (m : z ≠ r) (n : z ≠ s) :
    ∃ y ∈ V, (y,z) ∈ E ∧ (H y ↔ H z) := by
  by_cases a : H z
  · obtain ⟨y,j,k,b⟩ := p.1 _ i a n
    exact ⟨y,j,k,iff_of_true b a⟩
  obtain ⟨y,j,k,b⟩ := p.2 _ i a m
  exact ⟨y,j,k,iff_of_false b a⟩

theorem mark_forced (t : directed E) (l : source V E r)
    (p : cutColor V E r s H) (q : cutColor V E r d J) (m : d ≤ s)
    (ret : ∀ i ∈ V, i ≠ z → (parents E i).card ≤ 1)
    (g : compatible V E r s z H y) (h : compatible V E r d z J y)
    (i : a ∈ V) (u : H a) : J s ↔ J a := by
  refine p.1.mark t i u ?_
  intro v w c n
  have lt := (p.1.start t w c).2.2.lt_of_ne (Ne.symm n)
  have v1 : v ≠ d := by omega
  have v2 : v ≠ r := by
    have := (l.2.start t (p.1.start t w c).1 trivial).2.2
    omega
  by_cases b : v = z
  · subst v
    obtain ⟨k,e,a⟩ := g w v2 n
    exact ⟨y,k,e,a.mpr c,(h w v2 v1).2.2⟩
  obtain ⟨x,k,e,q1⟩ := p.parent w v2 n
  obtain ⟨x',_,e',q2⟩ := q.parent w v2 v1
  have eq : x = x' := card_le_one.mp (ret v w b) _ (in_parents.mpr e) _ (in_parents.mpr e')
  subst x'
  exact ⟨x,k,e,q1.mpr c,q2⟩

theorem other_label (n : 3 ≤ X.card) (a b : ℕ) : ∃ i ∈ X, i ≠ a ∧ i ≠ b := by
  by_contra! k
  have sub : X ⊆ {a,b} := by
    intro x j
    by_cases e : x = a
    · simp [e]
    simp [k _ j e]
  have := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at this
  omega

theorem unique_mark (t : directed E) (l : carrier V E r X O L)
    (n : 3 ≤ X.card) (ret : ∀ i ∈ V, i ≠ z → (parents E i).card ≤ 1)
    (p : cutColor V E r s H) (a1 : a ∈ X) (a2 : ∀ i ∈ X, H (L i) ↔ i ≠ a)
    (q : cutColor V E r d J) (b1 : b ∈ X) (b2 : ∀ i ∈ X, J (L i) ↔ i ≠ b)
    (g : compatible V E r s z H y) (h : compatible V E r d z J y) : a = b := by
  obtain ⟨i,w,u,v⟩ := other_label n a b
  by_contra ne
  rcases le_total d s with m|m
  · have f {a : ℕ} := mark_forced (a := a) t l.origin p q m ret g h
    have k := (f (l.present i w) ((a2 i w).mpr u)).mpr ((b2 i w).mpr v)
    exact (b2 _ b1).mp ((f (l.present b b1) ((a2 _ b1).mpr (Ne.symm ne))).mp k) rfl
  have f {a : ℕ} := mark_forced (a := a) t l.origin q p m ret h g
  have k := (f (l.present i w) ((b2 i w).mpr v)).mpr ((a2 i w).mpr u)
  exact (a2 _ a1).mp ((f (l.present a a1) ((b2 _ a1).mpr ne)).mp k) rfl

end DominantTaxa
