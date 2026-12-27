module

public import ComparableLadder.Geometry
public import ComparableLadder.Sides

@[expose] public section

namespace ComparableLadder

namespace Net
open Proof
open scoped Classical

variable {N : Net} {S T : Set ℕ} {u v w t p q r x y z a b c d l : ℕ}

@[simp] theorem zone_iff : x ∈ N.zone p ↔ x ∈ N.X ∧ N.visible p x := by
  simp [zone]

@[simp] theorem region_iff : x ∈ N.region p b ↔ x ∈ N.X ∧ N.reaches p x ∧ x ≠ b := by
  simp [region]

namespace Side

variable (H : N.normal) (D : N.Side b r p q d l)

include H D

theorem chosen : l ∈ N.zone p := zone_iff.mpr ⟨D.member,dominates H (D.track H)⟩

theorem sub : N.zone p ⊆ N.region p b := by
  intro i hi
  obtain ⟨h,hp⟩ := zone_iff.mp hi
  exact region_iff.mpr ⟨h, visible_reach H h hp,
    fun he => D.toFork.excluded H (he ▸ hp)⟩

theorem split_left (x : ℕ) (hx : x ∈ N.X) (hv : x ∉ N.zone p) (hn : x ≠ b) :
    N.displays b l x :=
  D.toFork.zone_split H (dominates H (D.track H)) D.member
    (fun hh => hv (zone_iff.mpr ⟨hx,hh⟩)) hx hn

theorem together_left (x : ℕ) (hx : x ∈ N.zone p) : ¬ N.displays b l x :=
  D.together H (zone_iff.mp hx).2

theorem substitute {d' l' : ℕ} (E : N.Side b r q p d' l')
    (x y : ℕ) (hx : x ∈ N.region p b) (hy : y ∈ N.X) (hn : y ≠ b) (_hne : x ≠ y)
    (h : N.displays b y l') : N.displays x y b := by
  obtain ⟨hm,hr,hx'⟩ := region_iff.mp hx
  exact D.toFork.exchange H hr hm hx' hy hn (dominates H (E.track H)) h

end Side

theorem screened_oriented {U : Finset ℕ} (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (h : Screen N.X N.displays a b W U) (test : ∃ c ∈ W, c ∈ U) (r : ℕ) (he : N.edge r b) (hr : N.retic r) :
    N.Oriented a b W := by
  obtain ⟨p,q,hp,hq,hne⟩ := hr
  let F : N.Fork b r p q := ⟨h.right,he,hp,hq,hne⟩
  obtain ⟨d,l,D⟩ := F.side H
  obtain ⟨e,m,E⟩ := F.flip.side H
  let D₀ : Sides N.X N.displays b := {
    label := fun i => if i then m else l
    child := fun i => if i then e else d
    visible := fun i => N.zone (if i then q else p)
    below := fun i => N.region (if i then q else p) b
    leftSymm := fun _ _ _ h => h.rev
    member := by rintro (_|_); exact D.chosen H; exact E.chosen H
    incl := by rintro (_|_); exact D.sub H; exact E.sub H
    actual := fun _ _ hx => (region_iff.mp hx).1
    rightOut := fun _ hx => (region_iff.mp hx).2.2 rfl
    separate := by
      rintro (_|_) hi
      · exact E.away H (region_iff.mp hi).2.1
      exact D.away H (region_iff.mp hi).2.1
    leaf := by rintro (_|_); exact D.force_label H; exact E.force_label H
    split := by rintro (_|_); exact D.split_left H; exact E.split_left H
    together := by rintro (_|_); exact D.together_left H; exact E.together_left H
    exchange := by rintro (_|_); exact D.substitute H E; exact E.substitute H D
    locate := by
      obtain ⟨u,hu⟩ := F.above H
      obtain ⟨v,hv⟩ := F.flip.above H
      rcases pair_placement H F hu hv with huv|h₁|h₂
      · subst v
        exact Or.inl fun _ h₁ h₂ h₃ => D.common H hu hv h₁ h₂ h₃
      · exact Or.inr ⟨false,D.apart H hu h₁⟩
      exact Or.inr ⟨true,E.apart H hv h₂⟩
  }
  obtain ⟨i,h₁,h₂⟩ := screened_side _ _ _ _ _ D₀ h test
  cases i with
  | false =>
    change d = a at h₁
    exact ⟨h.left,r,p,q,F,h₁ ▸ D.branch.left,h₂.symm⟩
  | true =>
    change e = a at h₁
    exact ⟨h.left,r,q,p,F.flip,h₁ ▸ E.branch.left,h₂.symm⟩

theorem recognized (N : Net) (H : N.normal) (a b : ℕ) (W : Finset ℕ)
    (h : Candidate N.X N.displays a b W) (r : ℕ) (he : N.edge r b) (hr : N.retic r) :
    N.Oriented a b W := by
  obtain ⟨c,hc⟩ := h.nonempty
  exact screened_oriented N H a b W h ⟨c,hc,hc⟩ r he hr

end Net
end ComparableLadder
