module

public import TripletPareto.FiveHierarchy

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {H : Family (Fin 5)}

theorem five_best : winsFive (fiveTree fiveV) ∧ fiveScore (fiveTree fiveV) = 18 := by
  have e := (five_agrees five_witness).trans five_value
  exact ⟨⟨(five_binary five_witness).1,fun _ h => Nat.le_trans (five_bound h).1 (Nat.le_of_eq e.symm)⟩,e⟩

theorem wins_value (m : winsFive H) : fiveScore H = 18 := by
  have h := m.2 _ five_best.1.1
  exact Nat.le_antisymm (five_bound m.1).1 (five_best.2 ▸ h)

theorem force_five_triple (m : winsFive H) : Shows H 0 1 2 := by
  have f := (five_bound m.1).2 (wins_value m)
  have a : Shows H 0 3 2 := f (0,3,2) (by decide) (by decide) (by decide)
  have b : Shows H 1 3 2 := f (1,3,2) (by decide) (by decide) (by decide)
  exact combine_show m.1 a (flip_show b)

theorem winner_shows (m : winsFive H) (q : Triple) (d : q ∈ withoutFive)
    (w : Displays fiveV q) : Restricts H wrap q := by
  rcases five_support q d w with rfl|a
  · exact force_five_triple m
  exact (five_bound m.1).2 (wins_value m) q d w a

theorem old_pair_order : ∀ x y z : Fin 5, x ≠ y →
    ∀ M ∈ cladeList fiveV, Separates M (original x,original y,original z) →
    ((original x,original y,original z) ∈ withoutFive ∧
      Displays fiveV (original x,original y,original z)) ∨
    ((original y,original x,original z) ∈ withoutFive ∧
      Displays fiveV (original y,original x,original z)) := by
  decide +kernel

theorem wrap_original : ∀ x, wrap (original x) = x := by decide +kernel

theorem five_unique (m : winsFive H) : SameShape H (fiveTree fiveV) := by
  apply same_from_triples _ List.mem_finRange m.1 (five_binary five_witness)
  intro x y z d u
  rw [crop_shows] at u
  obtain ⟨M,a,b⟩ := u
  rcases old_pair_order x y z d M a b with ⟨h,a⟩|⟨h,a⟩
  · simpa only [Restricts,wrap_original] using winner_shows m _ h a
  apply flip_show
  simpa only [Restricts,wrap_original] using winner_shows m _ h a

theorem five_star_shape : SameShape starFive (fiveTree fiveV) := by
  intro C d
  exact ⟨fun h => h _ five_best.1,fun v _ m => (five_unique m C d).mpr v⟩

theorem five_star_displays : Shows starFive 0 1 2 := by
  obtain ⟨C,v,a,b,c⟩ := force_five_triple five_best.1
  have pr : Proper C := ⟨⟨0,1,a,b,by decide⟩,2,c⟩
  exact ⟨_,(five_star_shape C pr).mpr v,a,b,c⟩

/-- `thm:five` On five labels, binary inputs unanimously reject a resolution forced by the strict consensus of all maximizers. -/
theorem unsupported_five :
    fiveInputs.Nodup ∧
    (∀ t ∈ fiveInputs, Binary (fiveTree t) ∧ ¬Shows (fiveTree t) 0 1 2 ∧
      (Shows (fiveTree t) 0 2 1 ∨ Shows (fiveTree t) 1 2 0)) ∧
    Binary (fiveTree fiveV) ∧ winsFive (fiveTree fiveV) ∧ fiveScore (fiveTree fiveV) = 18 ∧
    (∀ K, winsFive K → SameShape K (fiveTree fiveV) ∧ Shows K 0 1 2) ∧
    Shows starFive 0 1 2 ∧ SameShape starFive (fiveTree fiveV) := by
  refine ⟨five_distinct,?_,five_binary five_witness,five_best.1,five_best.2,
    fun _ m => ⟨five_unique m,force_five_triple m⟩,five_star_displays,five_star_shape⟩
  intro t h
  have a := in_examples h
  have b := five_conflicts _ h
  refine ⟨five_binary a,fun s => b.1 ((crop_restrict a (0,1,2) (by decide)).mp s),?_⟩
  exact b.2.imp ((crop_restrict a (0,2,1) (by decide)).mpr)
    ((crop_restrict a (1,2,0) (by decide)).mpr)

end
end TripletPareto
