module

public import TemporalRefinement.Peel
public import TemporalRefinement.Recovery

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

variable {F : Finset V} {i a : ℕ}


theorem Fits.plays (hp : good P) (hg : Fits m G P.taxa q)
    (hrows : ∀ t ∈ P.rows, HasRow G P.taxa q t) (hk : rank G ≤ k) :
    Plays m P k := by
  induction hn : P.taxa.card using Nat.strong_induction_on generalizing G q P k with
  | ind n ih =>
    by_cases he : P.taxa.card = 1
    · exact Plays.done he
    have hm : 2 ≤ P.taxa.card := by have := card_pos.mpr hp.1;omega
    obtain ⟨x,r,he⟩ := hg.latest_event hm
    obtain ⟨H,p,D,h⟩ := he.peel hg
    have hu (t : Row) (ht : t ∈ P.rows) := (h.has_iff (hp.2.2 t ht)).mp (hrows t ht)
    have hmove : Move m P x D := ⟨h.live,h.inside,h.donors,h.cap,fun t ht => (hu t ht).1⟩
    refine .pick hmove (j := rank H) ?_ (h.charge ▸ hk)
    have hlt : (restrict P x).taxa.card < n := by
      rw [restrict_taxa,card_erase_of_mem h.live];omega
    refine ih _ hlt (hmove.good hp) (h.shrink hg) ?_ (le_refl _) rfl
    intro u hu'
    obtain ⟨t,ht,rfl⟩ := restrict_mem.mp hu'
    exact (hu t ht).2

theorem network_to_picks (hp : good P) (hf : Feasible m P k) : Plays m P k := by
  obtain ⟨G,hg,hk,hrows⟩ := hf
  exact Fits.plays hp (from_valid hg) hrows hk

end TemporalRefinement
