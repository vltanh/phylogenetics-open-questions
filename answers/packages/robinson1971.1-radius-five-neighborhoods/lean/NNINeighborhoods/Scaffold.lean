import NNINeighborhoods.Excursion
import NNINeighborhoods.ScaffoldDefs
namespace NNINeighborhoods
variable {V E : Type*} [DecidableEq E] {R : V → V → Prop}

theorem fixed_walk_forget (f : V → Finset E) (shared : Finset E)
    {k : ℕ} {a b : V} (w : WalkN (FixedStep R f shared) k a b) : WalkN R k a b := by
  induction w with
  | refl v => exact WalkN.refl v
  | cons huv hvw ih => exact WalkN.cons huv.1 ih

/-- Full short-ball transport. Only the <=3-split local path interface is
assumed; the existence or optimality of a global preserving path is proved. -/
theorem radius_five_ball_transport (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    (a b : V) (r : ℕ) (hr : r ≤ 5)
    (hsmall : (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    ReachWithin R r a b ↔ ReachWithin (FixedStep R f (f a ∩ f b)) r a b := by
  constructor
  · rintro ⟨k, hk, path⟩
    obtain ⟨q, hq, fixed⟩ := radius_five_preserving f C hcoherent hcomplete hstep path
      (by omega) hsmall
    exact ⟨q, by omega, fixed⟩
  · rintro ⟨k, hk, path⟩
    exact ⟨k, hk, fixed_walk_forget f (f a ∩ f b) path⟩

theorem radius_five_sphere_transport (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    (a b : V) (r : ℕ) (hr : r ≤ 5)
    (hsmall : (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    ExactSphere R r a b ↔ ExactSphere (FixedStep R f (f a ∩ f b)) r a b := by
  have hreach := radius_five_ball_transport f C hcoherent hcomplete hstep a b r hr hsmall
  have hlower : ∀ k, k < r →
      (ReachWithin R k a b ↔ ReachWithin (FixedStep R f (f a ∩ f b)) k a b) := by
    intro k hk
    exact radius_five_ball_transport f C hcoherent hcomplete hstep a b k (by omega) hsmall
  unfold ExactSphere
  constructor
  · rintro ⟨hr', hmin⟩
    refine ⟨hreach.mp hr', ?_⟩
    intro k hk hp
    exact hmin k hk ((hlower k hk).mpr hp)
  · rintro ⟨hr', hmin⟩
    refine ⟨hreach.mpr hr', ?_⟩
    intro k hk hp
    exact hmin k hk ((hlower k hk).mp hp)

/-- Uniform sphere-set equality, so all finite counts are preserved without
an oracle for the unrestricted distance. -/
theorem radius_five_sphere_sets [Fintype V] (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    (a : V) (r : ℕ) (hr : r ≤ 5)
    (hsmall : ∀ b, (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    sphereSet R r a = scaffoldSphereSet R f r a := by
  classical
  ext b
  simpa [sphereSet, scaffoldSphereSet] using
    radius_five_sphere_transport f C hcoherent hcomplete hstep a b r hr (hsmall b)

end NNINeighborhoods
