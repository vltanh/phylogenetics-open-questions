module

public import SideProfiles.Defs

@[expose] public section

namespace SideProfiles

/-- The implication from absence of a forbidden profile uses the obstruction premise. -/
theorem exclude_forbidden_suffices (obstruction : HasForbidden) (S : Set Profile)
    (excludes : ∀ t ∈ S, ¬ forbidden t) : sufficient S := by
  intro n hn N allowedN
  by_contra h
  obtain ⟨U, t, shape, bad⟩ := obstruction hn N h
  exact excludes t (allowedN U t shape) bad

/-- The reverse implication requires an ambient-class competitor for every sharp witness. -/
theorem sufficient_excludes_forbidden (witnesses : HasSharpWitnesses) (S : Set Profile)
    (hs : sufficient S) : ∀ t ∈ S, ¬ forbidden t := by
  intro t ht bad
  obtain ⟨n, hn, N, ⟨U, _, unique⟩, ambiguous⟩ := witnesses t bad
  apply ambiguous (hs n hn N ?_)
  intro V p shape
  simpa only [(unique V p shape).2] using ht

/-- The exact side-profile rule conditional on the local graph obstruction and witnesses. -/
theorem sharp_rule (obstruction : HasForbidden) (witnesses : HasSharpWitnesses)
    (S : Set Profile) : sufficient S ↔ ∀ t ∈ S, ¬ forbidden t :=
  ⟨sufficient_excludes_forbidden witnesses S, exclude_forbidden_suffices obstruction S⟩

/-- A sorted middle port count of at least two excludes the local obstruction. -/
theorem two_ports_suffice (obstruction : HasForbidden) {n : ℕ} (hn : 2 ≤ n)
    (N : Network n) (h : ∀ U t, theta N U t → 2 ≤ t.2.1) : identifiable N := by
  by_contra ambiguous
  obtain ⟨U, t, shape, bad⟩ := obstruction hn N ambiguous
  have high := h U t shape
  rcases bad with rfl | rfl | rfl <;> change 2 ≤ 1 at high <;> omega

end SideProfiles
