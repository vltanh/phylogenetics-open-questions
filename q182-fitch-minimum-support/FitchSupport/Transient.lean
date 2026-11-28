import FitchSupport.Recurrence

namespace FitchSupport
variable {p : ℕ} {f : ℕ → ℕ}

private theorem one_le (L : Law (2*p) f) (h : ℕ) : 1 ≤ f h :=
  L.initial ▸ L.mono (Nat.zero_le h)

private theorem le_one_iff (L : Law (2*p) f) (h : ℕ) : f h ≤ 1 ↔ h=0 := by
  constructor
  · intro H
    by_contra hz
    obtain ⟨d,hd⟩ := L.attain h (by omega)
    have := one_le L (h-d.left)
    have := one_le L (h-d.right)
    omega
  · rintro rfl; rw [L.initial]

theorem le_two_iff (hp : 0<p) (L : Law (2*p) f) (h : ℕ) : f h ≤ 2 ↔ h≤p := by
  constructor
  · intro H
    by_cases hz : h=0
    · omega
    obtain ⟨d,hd⟩ := L.attain h (by omega)
    have := one_le L (h-d.left)
    have := one_le L (h-d.right)
    have hl := (le_one_iff L (h-d.left)).mp (by omega)
    have hr := (le_one_iff L (h-d.right)).mp (by omega)
    have := d.budget
    omega
  · intro small
    by_cases hz : h=0
    · simp [hz,L.initial]
    let d : Split (2*p) := ⟨p,p,hp,hp,by omega⟩
    have H := L.upper h (by omega) d
    change f h ≤ f (h-p)+f (h-p) at H
    simpa [Nat.sub_eq_zero_of_le small,L.initial] using H

theorem le_three_iff (hp : 0<p) (L : Law (2*p) f) (h : ℕ) :
    f h ≤ 3 ↔ 2*h ≤ 3*p+1 := by
  constructor
  · intro H
    by_cases hz : h=0
    · omega
    obtain ⟨d,hd⟩ := L.attain h (by omega)
    have := one_le L (h-d.left)
    have := one_le L (h-d.right)
    have hl := le_one_iff L (h-d.left)
    have hr := le_one_iff L (h-d.right)
    have h₂l := le_two_iff hp L (h-d.left)
    have h₂r := le_two_iff hp L (h-d.right)
    have := d.budget
    omega
  · intro H
    by_cases hs : h≤p
    · have := (le_two_iff hp L h).2 hs; omega
    let d : Split (2*p) := ⟨h,2*p+1-h,by omega,by omega,by omega⟩
    have U := L.upper h (by omega) d
    change f h ≤ f (h-h)+f (h-(2*p+1-h)) at U
    rw [Nat.sub_self,L.initial] at U
    have := (le_two_iff hp L (h-(2*p+1-h))).2 (by omega)
    omega

/-- For every even alphabet of size at least ten the stated height r+1 cutoff fails. -/
theorem infinite_early_exceptions (hp : 5≤p) (L : Law (2*p) f) :
    f (2*p+2)=5 ∧ f (p+2)=3 ∧ f (p+1)=3 := by
  have pos : 0<p := by omega
  have exactThree (h : ℕ) (hh : p<h) (le : 2*h≤3*p+1) : f h=3 := by
    have := le_two_iff pos L h
    have := (le_three_iff pos L h).2 le
    omega
  refine ⟨?_,exactThree _ (by omega) (by omega),exactThree _ (by omega) (by omega)⟩
  let d : Split (2*p) := ⟨p-1,p+2,by omega,by omega,by omega⟩
  have U := L.upper (2*p+2) (by omega) d
  change f (2*p+2) ≤ f (2*p+2-(p-1))+f (2*p+2-(p+2)) at U
  rw [show 2*p+2-(p-1)=p+3 by omega,show 2*p+2-(p+2)=p by omega] at U
  have := exactThree (p+3) (by omega) (by omega)
  have := (le_two_iff pos L p).2 (by omega)
  obtain ⟨w,eq⟩ := L.attain (2*p+2) (by omega)
  have l := w.left_pos
  have r := w.right_pos
  have b := w.budget
  have E := le_one_iff L (2*p+2-w.left)
  have F := le_one_iff L (2*p+2-w.right)
  have G := le_two_iff pos L (2*p+2-w.left)
  have H := le_two_iff pos L (2*p+2-w.right)
  omega

end FitchSupport
