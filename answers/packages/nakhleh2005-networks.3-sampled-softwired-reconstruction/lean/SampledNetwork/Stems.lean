module

public import SampledNetwork.Frontier

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j k l d : X} {τ : V → ℕ}
open Network

namespace Frontier
variable {F : Frontier N S} {h r : V}


/-- A selected branch with no side leaves before the terminal. -/
def Stem (F : Frontier N S) (s : V → V) (p : V) (i : X) :=
  N.Down s p (F.tip i) ∧ ∀ j ∈ S, i ≠ j → ∀ u,
    N.Down s u (F.tip i) → N.Down s u (F.tip j) → N.Down s u p

lemma direct (F : Frontier N S) (hi : i ∈ S) (a : N.arc p (F.tip i)) (s : V → V) :
    F.Stem s p i := by
  have e := F.pin hi a s
  refine ⟨.single e,?_⟩
  intro j hj ne u ui uj
  rcases F.net.core.down_last e ui with rfl|r
  · exact (ne (F.unique hi hj (down_above uj))).elim
  exact r

lemma single_child (F : Frontier N S) (n : N.retic h) (a : N.arc h (F.tip i))
    (hi : i ∈ S) (hj : j ∈ S) (e : N.Down s h (F.tip j)) : i = j := by
  rcases e.cases_head with eq|⟨v,b,d⟩
  · exact ((F.not_tip (F.here hj) (eq ▸ n)).2 _ hj rfl).elim
  rw [one_ch (F.net.core.retic_out n) b.1 a] at d
  exact F.unique hi hj (down_above d)

lemma via (F : Frontier N S) (hi : i ∈ S) (n : N.retic h) (a : N.arc h (F.tip i))
    (e : N.switchArcs s p h) : F.Stem s p i := by
  have d := F.direct hi a s
  refine ⟨.head e d.1,?_⟩
  intro j hj ne u ui uj
  rcases F.net.core.down_last e (d.2 j hj ne u ui uj) with rfl|r
  · exact (ne (F.single_child n a hi hj uj)).elim
  exact r

lemma Stem.pin_pair (c : F.Stem s p i) (d : F.Pair s i j)
    (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k)
    (a : N.Down s p (F.tip k)) : j = k := by
  by_contra ne
  obtain ⟨u,e,f,g⟩ := d _ hk ik ne
  exact g ((c.2 j hj ij u e f).trans a)

lemma no_sibling (F : Frontier N S) (hi : i ∈ S) (a : N.arc p (F.tip i))
    (b : N.arc p v) (ne : F.tip i ≠ v) : ¬N.Above v (F.tip i) := by
  intro r
  rcases r.cases_tail with eq|⟨u,e,d⟩
  · exact ne eq
  rw [F.pinned hi d a] at e
  exact F.net.core.no_return b e

lemma same_child (F : Frontier N S) (a : N.switchArcs s u v) (b : N.switchArcs s u w)
    (r : N.Down s v z) (d : N.Down s w z) : v = w := by
  rcases F.net.core.comparable r d with e|e
  · exact (F.net.core.down_last b e).resolve_right (fun t => F.net.core.no_return a.1 (down_above t))
  exact ((F.net.core.down_last a e).resolve_right
    (fun t => F.net.core.no_return b.1 (down_above t))).symm

def HasPartner (F : Frontier N S) (i : X) :=
  ∀ s, N.legalSwitch s → ∃ j ∈ S, i ≠ j ∧ F.Pair s i j

lemma expose (F : Frontier N S) (hu : F.internal u) (two : N.outdegree u = 2)
    (tr : N.arc p h) (safe : ¬N.arc u h) :
    ∃ s, N.legalSwitch s ∧ s h = p ∧ ∃ j ∈ S, ∃ k ∈ S, j ≠ k ∧
      N.Down s u (F.tip j) ∧ N.Down s u (F.tip k) := by
  obtain ⟨pos,full⟩ := F.full hu.1 hu.2
  obtain ⟨v,b,o⟩ := F.net.tree_child pos
  obtain ⟨w,ne,c,_⟩ := F.net.fork two b
  obtain ⟨j,hj,lj⟩ := F.end_of_line (full _ b)
  obtain ⟨k,hk,lk⟩ := F.end_of_line (full _ c)
  obtain ⟨t,ht⟩ := N.choose_switch
  let s := Function.update (Function.update t h p) w u
  have a := legal_edge b o s
  have d : N.switchArcs s u w := ⟨c, fun _ => Function.update_self ..⟩
  have hw : h ≠ w := fun e => safe (e.symm ▸ c)
  refine ⟨s,update_legal (update_legal ht tr) c,by simp [s,hw],
    j,hj,k,hk,?_,.head a (line_down s lj),.head d (line_down s lk)⟩
  rintro rfl
  exact ne (F.same_child a d (line_down s lj) (line_down s lk))

lemma force_leaf (F : Frontier N S) (pairs : F.HasPartner i)
    (hu : u ∈ F.U) (one : N.indegree u = 1) (tr : N.arc p h) (safe : ¬ N.arc u h)
    (forced : ∀ s, s h = p → F.Stem s p i ∧ N.Down s p u)
    (outside : ¬ N.Above u (F.tip i)) : ∃ j ∈ S, F.tip j = u := by
  apply F.point hu
  intro inside
  have ne : u ≠ N.root := by intro e; rw [e,F.net.2.2.1] at one; contradiction
  have two := ((F.net.core.degrees ne (F.full hu inside.2).1).resolve_right
    (fun e => by have := e.1; omega)).2
  obtain ⟨s,hs,sel,j,hj,k,hk,jk,a,b⟩ := F.expose inside two tr safe
  obtain ⟨c,d⟩ := forced s sel
  obtain ⟨l,hl,il,pair⟩ := pairs s hs
  have ij : i ≠ j := by rintro rfl; exact outside (down_above a)
  have ik : i ≠ k := by rintro rfl; exact outside (down_above b)
  exact jk ((c.pin_pair pair hl hj il ij (d.trans a)).symm.trans
    (c.pin_pair pair hl hk il ik (d.trans b)))

lemma sister (F : Frontier N S) (n : N.retic h) (a : N.arc p h) :
    ∃ u, N.arc p u ∧ N.indegree u = 1 ∧ ∀ v, N.arc p v → v = h ∨ v = u := by
  obtain ⟨u,_,b,c⟩ := F.net.fork (F.net.side n a).1 a
  obtain ⟨v,e,one⟩ := F.net.tree_child (positive_out a)
  rcases c _ e with rfl|rfl
  · unfold retic at n; omega
  exact ⟨_,b,one,c⟩

lemma hybrid_side (F : Frontier N S) (hi : i ∈ S) (pairs : F.HasPartner i)
    (n : N.retic h) (a : N.arc h (F.tip i)) (e : N.arc p h) :
    ∃ j ∈ S, i ≠ j ∧ N.arc p (F.tip j) := by
  obtain ⟨u,b,one,_⟩ := F.sister n e
  have safe : ¬ N.arc u h := by
    intro gu
    have lt := F.sync.step b one
    rw [F.sync.flat e n,F.sync.flat gu n] at lt
    exact lt_irrefl _ lt
  have outside : ¬ N.Above u (F.tip i) := by
    intro r
    rcases r.cases_tail with eq|⟨w,uw,d⟩
    · rw [eq] at a
      exact F.net.core.arc_ne e (one_pa one b a)
    rw [F.pinned hi d a] at uw
    have := (F.sync.step b one).trans_le (F.sync.mono uw)
    rw [F.sync.flat e n] at this
    exact lt_irrefl _ this
  have hp := F.under e (F.closed a (F.here hi))
  obtain ⟨j,hj,rfl⟩ := F.force_leaf pairs ((F.full hp.1 hp.2).2 _ b) one e safe
    (fun s eq => ⟨F.via hi n a ⟨e,fun _ => eq⟩,.single (legal_edge b one s)⟩) outside
  exact ⟨j,hj,by rintro rfl; exact outside .refl,b⟩

end Frontier

end

end SampledNetwork
