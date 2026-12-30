module

public import MuFingerprint.RankDefs

@[expose] public section

namespace MuFingerprint

theorem rank_exact {V I A : Type*} (key : V → I → A) (step : (V → ℕ) → (V → A) → V → ℕ)
    (h : Ranked key step) (order : List I) (cover : ∀ i, i ∈ order) (u v : V) :
    streamRank key step order (fun _ => 0) u = streamRank key step order (fun _ => 0) v ↔
    key u = key v := by
  have aux (l : List I) (r : V → ℕ) :
      streamRank key step l r u = streamRank key step l r v ↔
        r u = r v ∧ ∀ i ∈ l, key u i = key v i := by
    induction l generalizing r with
    | nil => simp [streamRank]
    | cons i l ih =>
      change streamRank key step l (step r (fun x => key x i)) u =
        streamRank key step l (step r (fun x => key x i)) v ↔ _
      rw [ih, h]
      simp [and_assoc]
  rw [aux]
  exact ⟨fun e => funext fun i => e.2 i (cover i), fun e => ⟨rfl, fun i _ => congrFun e i⟩⟩

end MuFingerprint
