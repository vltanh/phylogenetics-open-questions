module
public import BridgePaths
public import Mathlib
@[expose] public section

namespace LevelTwo
open NetworkDistances
variable {V : Type*}

/-- For distinct tips on distinct ports, shortest distance three recovers
the actual edge between the ports. The assumptions are just pendant-tip
incidence and distinctness of the four displayed vertices. -/
theorem three_iff_ports {G : SimpleGraph V} {a u v b : V}
    (distinct : [a,u,v,b].Nodup)
    (left : ∀ w, G.Adj a w ↔ w=u) (right : ∀ w, G.Adj b w ↔ w=v) :
    Extreme .low (spectrum G a b) 3 ↔ G.Adj u v := by
  classical
  have d : a ≠ u ∧ a ≠ v ∧ a ≠ b ∧ u ≠ v ∧ u ≠ b ∧ v ≠ b := by
    simpa [List.nodup_cons,not_or,and_assoc] using distinct
  constructor
  · rintro ⟨⟨l,path,len⟩,_⟩
    cases path with
    | nil => simp at len
    | @step _ x _ l ax px fresh =>
      obtain rfl := (left x).mp ax
      cases px with
      | nil => simp at len
      | @step _ y _ l xy py _ =>
        cases py with
        | nil => simp at len
        | @step _ z _ l yz pz _ =>
          cases pz with
          | nil =>
            obtain rfl := (right y).mp (G.adj_symm yz)
            exact xy
          | step => simp at len
  · intro uv
    refine ⟨⟨[u,v,b],?_,rfl⟩,?_⟩
    · apply Route.step ((left u).mpr rfl)
      · apply Route.step uv
        · exact Route.step (G.adj_symm ((right v).mpr rfl)) (.nil b) (by simp [d.2.2.2.2.2])
        · simp [d.2.2.2.1,d.2.2.2.2.1]
      · simp [d.1,d.2.1,d.2.2.1]
    · rintro _ ⟨l,path,rfl⟩
      change 3 ≤ l.length
      cases path with
      | nil => exact False.elim (d.2.2.1 rfl)
      | @step _ x _ l ax px _ =>
        obtain rfl := (left x).mp ax
        cases px with
        | nil => exact False.elim (d.2.2.2.2.1 rfl)
        | @step _ y _ l xy py _ =>
          cases py with
          | nil => exact False.elim (d.2.2.2.1 ((right _).mp (G.adj_symm xy)))
          | step => simp

/-- All possible slot assignments and orientations of c observed paths. -/
abbrev SlotRows (c : ℕ) := (Fin c ↪ Fin 4) × (Fin c → Bool)

theorem slotRows_bound (c : ℕ) (hc : c ≤ 4) : Fintype.card (SlotRows c) ≤ 384 := by
  simp only [SlotRows,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_bool]
  interval_cases c <;> decide

end LevelTwo
