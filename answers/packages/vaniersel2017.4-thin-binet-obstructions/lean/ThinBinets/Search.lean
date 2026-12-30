module

public import ThinBinets.Greedy

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {F C : Type} [Field F] [Fintype F] [Fintype C] [Nonempty C]

omit [Field F] [Nonempty C] in
/-- `lem:trials` The number of trials is bounded by the table, line and sample-label choices. -/
theorem trial_count (C : Type) [Fintype C] (I : Finset F) :
    Fintype.card (Trial F C I) ≤
      3 ^ (Fintype.card C ^ 2) * (Fintype.card F ^ 2 * Fintype.card C ^ I.card) := by
  have bound : Fintype.card (PathTable C) ≤ 3 ^ (Fintype.card C ^ 2) := by
    refine (Fintype.card_le_of_injective (fun x : PathTable C => x.val)
      (fun a b h => Subtype.ext h)).trans_eq ?_
    simp [pow_two,pow_mul]
  simpa [Trial, ← pow_two] using
    Nat.mul_le_mul_right (Fintype.card F ^ 2 * Fintype.card C ^ I.card) bound

omit [Fintype C] [Nonempty C] in
theorem guess_agrees (w : Reward F) {p q : Plan C} (eq : p.call = q.call)
    (idx : F → ℕ) {I : Finset F} {u : F × F} {g h : F → C}
    (e : ∀ i ∈ I, g (line u i) = h (line u i)) (a : F → C) (x : F) (c : C) :
    approxChoice w p idx I u g a x c = approxChoice w q idx I u h a x c := by
  unfold approxChoice before estimate after bilateral
  rw [eq]
  congr 2
  exact sum_congr rfl fun i hi => by rw [e i hi]

/-- `thm:search` Enumerating the trials and taking a maximum gives a winner. -/
theorem search_exists (w : Reward F) (C : Type) [Fintype C] [Nonempty C]
    (idx : F → ℕ) (I : Finset F) :
    ∃ run : Trial F C I → Plan F, Tested w C idx I run ∧
      ∃ i, (∀ j, score w (run j) ≤ score w (run i)) ∧ Wins w C idx I (run i) := by
  let choose (r : PathTable C) := Classical.choose r.property
  have same (p : Plan C) : (choose ⟨p.call,p,rfl⟩).call = p.call :=
    Classical.choose_spec (show ∃ t : Plan C, t.call = p.call from ⟨p,rfl⟩)
  let guess (i : Trial F C I) (x : F) :=
    if h : ∃ j : I, line i.2.1 j = x then i.2.2 (Classical.choose h) else Classical.arbitrary C
  have picks (i : Trial F C I) := greedy_exists w (choose i.1) idx I i.2.1 (guess i)
  let a (i : Trial F C I) := Classical.choose (picks i)
  let run (i : Trial F C I) := (choose i.1).pull (a i)
  have : Nonempty (PathTable C) := ⟨⟨Plan.tips.call,Plan.tips,rfl⟩⟩
  obtain ⟨i,_,maxi⟩ := univ.exists_max_image (score w ∘ run) univ_nonempty
  refine ⟨run,?_,i,(fun j => maxi j (mem_univ _)),?_⟩
  · intro j
    refine ⟨choose j.1,guess j,a j,Classical.choose_spec j.1.property,?_,
      Classical.choose_spec (picks j),rfl⟩
    intro x hx
    unfold guess
    rw [dite_eq_left hx]
    exact ⟨_,Classical.choose_spec hx,rfl⟩
  intro p u g
  let j : Trial F C I := (⟨p.call,p,rfl⟩,u,fun x => g (line u x))
  have eg (l : F) (hl : l ∈ I) : guess j (line u l) = g (line u l) := by
    unfold guess
    have h : ∃ r : I, line j.2.1 r = line u l := ⟨⟨l,hl⟩,rfl⟩
    rw [dite_eq_left h]
    exact congrArg g (Classical.choose_spec h)
  have ec : (choose j.1).call = p.call := same p
  refine ⟨a j,?_,?_⟩
  · intro x c
    rw [← guess_agrees w ec idx eg,← guess_agrees w ec idx eg]
    exact Classical.choose_spec (picks j) x c
  · have h : score w ((choose j.1).pull (a j)) ≤ score w (run i) := maxi j (mem_univ j)
    simpa only [score,plan_pull,ec] using h

end
end ThinBinets
