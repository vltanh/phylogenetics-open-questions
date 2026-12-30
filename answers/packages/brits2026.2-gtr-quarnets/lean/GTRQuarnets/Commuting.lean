module

public import GTRQuarnets.Rotation
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets
open Finset

variable {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
  {pi : X → ℝ} {phi psi : Mode d → X → ℝ}

theorem rotation_tests {S : Population X Y Ω} {psi : Mode d → X → ℝ}
    (h : stationaryBasis pi phi) (k : stationaryBasis pi psi)
    (g : S.diagonal pi phi) (f : S.diagonal pi psi) (a b c e : Y) :
    (S.detects pi phi a b c ↔ S.detects pi psi a b c) ∧
    (EdgeTest (S.four phi a b c e) ↔ EdgeTest (S.four psi a b c e)) ∧
    (S.allows pi phi a b c e ↔ S.allows pi psi a b c e) := by
  exact ⟨Population.detects_change h k g f a b c,
    ⟨Population.edge_change h k g f a b c e, Population.edge_change k h f g a b c e⟩,
    ⟨Population.allows_change h k g f a b c e, Population.allows_change k h f g a b c e⟩⟩

theorem shared_mode {S : Population X Y Ω} {psi : Mode d → X → ℝ}
    (h : stationaryBasis pi phi) (k : stationaryBasis pi psi)
    (g : S.diagonal pi phi) (f : S.diagonal pi psi) (j : Mode d) (hj : j ≠ 0) :
    ∃ i, i ≠ 0 ∧ S.pair phi i = S.pair psi j := by
  obtain ⟨i,hi⟩ := supported h (mode_nonzero k j)
  refine ⟨i,?_,Population.common_pair h k g f i j hi⟩
  intro e
  subst i
  apply hi
  simpa [coeff, h.2.2.1, k.2.2.1, hj] using k.2.2.2.1 j 0

variable {I J : Type}

theorem Skeleton.match_in_basis [Finite Y] (hd : 2 ≤ d)
    (h : stationaryBasis pi phi) (k : stationaryBasis pi psi)
    {S : Population X Y Ω} (g : S.diagonal pi phi) (f : S.diagonal pi psi)
    {G : Skeleton Y I} {H : Skeleton Y J}
    (gg : G.fits pi phi S) (ff : H.fits pi psi S) (u : I) :
    ∃ t, (G.view u).Matches (H.view t) := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := (G.view u).branching
  obtain ⟨t,centre⟩ := H.median ((G.view u).neq ab) ((G.view u).neq ac) ((G.view u).neq bc)
  obtain ⟨j,_,hj,_⟩ := distinct_modes hd
  obtain ⟨i,hi,pair⟩ := shared_mode h k g f j hj
  refine ⟨t,View.same_view hd h k (gg u) (ff t) ?_
    (Population.detects_change h k g f) hi hj pair⟩
  intro x y
  have cut : S.together pi phi a b c x y ↔ S.together pi psi a b c x y :=
    ⟨Population.together_change h k g f _ _ _ _ _, Population.together_change k h f g _ _ _ _ _⟩
  exact (sectors_recovered hd h (gg u) ⟨ab,ac,bc⟩ x y).trans
    (cut.trans (sectors_recovered hd k (ff t) centre x y).symm)

theorem commuting_identification [Finite Y] (hd : 2 ≤ d) (G : Skeleton Y I) (H : Skeleton Y J)
    (S : Population X Y Ω) (g : G.commuting S d) (f : H.commuting S d) :
    G.Isomorphic H := by
  obtain ⟨p,K,x,r,h,e,m,u,t⟩ := g
  obtain ⟨q,L,y,s,k,o,n,v,w⟩ := f
  obtain ⟨i⟩ := G.internal
  obtain ⟨a,_⟩ := (G.view i).branching
  have eq := Population.marginal_unique (m a) (n a)
  subst q
  have D := Population.diagonal_of_paths h e m u
  have E := Population.diagonal_of_paths k o n v
  have A : G.fits p x S := fun j => View.to_modes h e (G.view j) (t j)
  have B : H.fits p y S := fun j => View.to_modes k o (H.view j) (w j)
  exact Skeleton.iso_of_views (Skeleton.match_in_basis hd h k D E A B)
    (Skeleton.match_in_basis hd k h E D B A)

theorem gtr_commuting (G : Skeleton Y I)
    (S : Population X Y Ω) (g : G.GTR S d) : G.commuting S d := by
  obtain ⟨p,K,⟨phi,r,h,_,e⟩,m,u,t⟩ := g
  exact ⟨p,K,phi,r.channels,h,e,m,u,t⟩

end GTRQuarnets
