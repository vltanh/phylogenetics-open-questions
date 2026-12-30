module

public import BinetCounts.Walk
public import BinetCounts.Structure

@[expose] public section
namespace BinetCounts

open Finset

theorem serial_walk (F H : ℕ → Type) [∀ i, Finite (F i)] [∀ i, Finite (H i)]
    (w : List ℕ) (hw : w ≠ []) :
    Nat.card (LowFibre F H w) =
      lowCount (fun i => Nat.card (F i)) (fun i => Nat.card (H i)) w ∧
    Nat.card (HighFibre F H w) =
      highCount (fun i => Nat.card (F i)) (fun i => Nat.card (H i)) w := by
  let f := fun i => Nat.card (F i)
  let h := fun i => Nat.card (H i)
  by_cases hl : 2 ≤ w.length
  · have he : Nat.card (LowFibre F H w) = lowCount f h w := by
      rw [bracketing_cardinality F H w hl,walk_recurrence f h w hl]
      apply sum_congr rfl
      intro k _
      have hp : w.take (k.val+1) ≠ [] := by
        intro e
        have he := congrArg List.length e
        simp only [List.length_take,List.length_nil] at he
        omega
      have hq : w.drop (k.val+1) ≠ [] := by
        intro e
        have he := congrArg List.length e
        simp only [List.length_nil,List.length_drop] at he
        omega
      rw [(serial_walk F H (w.take (k.val+1)) hp).2,
          (serial_walk F H (w.drop (k.val+1)) hq).1]
    refine ⟨he, ?_⟩
    rw [(bracketing_cardinality_base F H w hl).1, he]
    match w with
    | [] => contradiction
    | [_] => simp at hl
    | _ :: _ :: _ => rfl
  · match w with
    | [] => contradiction
    | [a] =>
      rw [(singleton_card F H).1,(singleton_card F H).2]
      simp [lowCount,highCount,walk]
    | _ :: _ :: _ => simp at hl
termination_by w.length
decreasing_by
  all_goals simp only [List.length_take,List.length_drop]
  all_goals omega

end BinetCounts
