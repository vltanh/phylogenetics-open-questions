module

public import QfmExact.Six

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}


private theorem at_minimum (p : PositiveMass t.taxa m)
    (h : TotalMass t.taxa m ≤ t.taxa.card) :
    Same (Input.ofTree t m) (Input.ofTree t (fun _ => 1)) := by
  have unit (i : ℕ) (hi : i ∈ t.taxa) : m i = 1 := by
    have sk : (t.taxa.erase i).card ≤ (t.taxa.erase i).sum m :=
      mass_bound fun j hj => p j (mem_erase.mp hj).2
    rw [card_erase_of_mem hi] at sk
    have pos := p i hi
    unfold TotalMass at h
    rw [← add_sum_erase _ _ hi] at h
    have h' := (Nat.add_le_add_left sk (m i)).trans h
    omega
  refine ⟨rfl,fun f => ?_⟩
  rw [tally_tree,tally_tree]
  refine sum_congr rfl ?_
  intro V hv
  exact congrArg (· * f (treeQuartet t V)) (prod_congr rfl
    (fun i hi => unit i ((mem_powersetCard.mp hv).1 hi)))

theorem six_bound : ScreenBound 6 := by
  intro t m p h sz
  have le := (mass_bound p).trans h
  by_cases eq : t.taxa.card = 5
  · exact five_screen t m eq p
  have same := at_minimum p (le_trans h (by omega))
  have s := six_screen t (by omega)
  intro A f ne
  apply (pass_screen_iff _ _ f).mpr
  intro ms pass
  obtain ⟨C,c,k⟩ := checked_improvement _ _ s A ms ne (same.pass pass)
  exact ⟨C,c,by rw [same.score,same.score]; exact k⟩

theorem six_recovery (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass) (bound : TotalMass tree.taxa mass ≤ 6) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  exact screened_recovery 6 six_bound tree mass binary positive bound

end QfmExact
