module

public import TypeFourteen.DisplayDefs

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen

set_option maxHeartbeats 1500000 in
theorem five_injective (rev : Bool) : Function.Injective (five rev) := by
  intro s t
  exact (show ∀ (o : Bool) (s t : Switch), five o s = five o t → s = t by decide +kernel) rev s t

set_option maxHeartbeats 1500000 in
theorem six_injective (rev : Bool) : Function.Injective (six rev) := by
  intro s t
  exact (show ∀ (o : Bool) (s t : Switch), six o s = six o t → s = t by decide +kernel) rev s t

theorem five_mixed (s : Switch) (h : mixed s) :
    five true (flipped s) = five false s := by
  unfold mixed at h
  exact (show ∀ s : Switch, ((∃ i, s i = true) ∧ ∃ j, s j = false) →
    five true (flipped s) = five false s by decide +kernel) s h

theorem six_extreme (rev : Bool) (s : Switch) :
    six (!rev) s ≠ six rev allLeft ∧ six (!rev) s ≠ six rev allRight := by
  exact (show ∀ (o : Bool) (s : Switch),
    six (!o) s ≠ six o allLeft ∧ six (!o) s ≠ six o allRight by decide +kernel) rev s

end TypeFourteenProof
