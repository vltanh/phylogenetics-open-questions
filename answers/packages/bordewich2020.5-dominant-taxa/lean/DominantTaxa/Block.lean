module
public import DominantTaxa.Color
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

def flat (E : Arcs) (B : Nodes) (H : ℕ → Prop) :=
  ∀ a ∈ B, ∀ b ∈ B, (a,b) ∈ E → (H a ↔ H b)

def constantOn (B : Nodes) (H : ℕ → Prop) := ∀ a ∈ B, ∀ b ∈ B, H a ↔ H b

theorem connected_iff : connectedOn E B ↔ ∀ H, flat E B H → constantOn B H := by
  constructor
  · intro c H h a i b j
    have p := c a i b j
    clear i j
    induction p with
    | refl => rfl
    | @tail x y _ t ih =>
      refine ih.trans ?_
      rcases t with ⟨u,v,m|m⟩
      · exact h x u y v m
      exact (h y v x u m).symm
  intro t a i b j
  let H (b : ℕ) := ReflTransGen (fun x y : ℕ => x ∈ B ∧ y ∈ B ∧
    ((x,y) ∈ E ∨ (y,x) ∈ E)) a b
  have f : flat E B H := by
    intro x p y q g
    exact ⟨fun h => ReflTransGen.tail h ⟨p,q,.inl g⟩,fun h => ReflTransGen.tail h ⟨q,p,.inr g⟩⟩
  exact (t H f _ i _ j).mp .refl

theorem flat.sub (g : flat E B H) (l : C ⊆ B) : flat E C H :=
  fun _ i _ j => g _ (l i) _ (l j)

structure Block (E : Arcs) (B : Nodes) : Prop where
  large : 3 ≤ B.card
  conn : connectedOn E B
  cut : ∀ x ∈ B, connectedOn E (B.erase x)

theorem Block.mono (h : Block F B)
    (l : ∀ a ∈ B, ∀ b ∈ B, (a,b) ∈ F → (a,b) ∈ E) : Block E B := by
  have f (D) (k : D ⊆ B) (c : connectedOn F D) : connectedOn E D := by
    apply connected_iff.mpr
    intro H p
    exact connected_iff.mp c H (fun a i b j e => p _ i _ j (l _ (k i) _ (k j) e))
  exact ⟨h.large,f _ (Subset.refl _) h.conn,fun x i => f _ (erase_subset _ _) (h.cut x i)⟩

theorem Block.without (h : Block E B) (x : ℕ) : connectedOn E (B.erase x) := by
  by_cases a : x ∈ B
  · exact h.cut _ a
  rw [erase_eq_of_notMem a]
  exact h.conn

theorem Block.third (h : Block E B) (u v : ℕ) : ∃ x ∈ B, x ≠ u ∧ x ≠ v := by
  by_contra! z
  have g : B ⊆ {u,v} := by
    intro i j
    by_cases m : i = u
    · simp [m]
    simp [z i j m]
  have t := (card_le_card g).trans (card_insert_le _ _)
  rw [card_singleton] at t
  have := h.large
  omega

theorem Block.bridge (h : Block E B)
    (p : ∀ a ∈ B, ∀ b ∈ B, (a,b) ∈ E → (H a ↔ H b) ∨ (a = u ∧ b = v)) :
    constantOn B H := by
  have f (x : ℕ) (m : x = u ∨ x = v) : constantOn (B.erase x) H := by
    apply connected_iff.mp (h.without _)
    intro a i b j e
    obtain ⟨o,l⟩ := mem_erase.mp i
    obtain ⟨q,k⟩ := mem_erase.mp j
    exact (p a l b k e).resolve_right fun g => m.elim
      (fun w => o (g.1.trans w.symm)) (fun w => q (g.2.trans w.symm))
  obtain ⟨z,i,j,k⟩ := h.third u v
  by_cases e : u = v
  · apply connected_iff.mp h.conn
    intro a m b n s
    exact (p _ m _ n s).elim id fun g => iff_of_eq (congrArg H (g.1.trans (e.trans g.2.symm)))
  have g (x) (m : x ∈ B) : H x ↔ H z := by
    by_cases t : x = u
    · subst x
      exact f v (.inr rfl) _ (mem_erase.mpr ⟨e,m⟩) _ (mem_erase.mpr ⟨k,i⟩)
    exact f u (.inl rfl) _ (mem_erase.mpr ⟨t,m⟩) _ (mem_erase.mpr ⟨j,i⟩)
  exact fun _ a _ b => (g _ a).trans (g _ b).symm

theorem cap.on (p : cap V E k) (v : B ⊆ V) (h : Block E B) :
    (B.filter fun x => (parents E x).card = 2).card ≤ k :=
  p B v h.large h.conn h.cut

end DominantTaxa
