module

public import NetworkNodalBounds.Wires

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

namespace Wires

variable (a : Wires N)

theorem head_exists (i : Fin n) : ∃ x, a.owner x = i ∧
    ∀ y, a.owner y = i → a.time x ≤ a.time y := by
  obtain ⟨x,hx,hm⟩ := exists_min_image (univ.filter (fun y => a.owner y = i)) a.time
    ⟨N.label i,mem_filter.mpr ⟨mem_univ _,a.label i⟩⟩
  exact ⟨x,(mem_filter.mp hx).2,fun y hy => hm _ (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

def first (i : Fin n) := (a.head_exists i).choose

theorem first_owner (i : Fin n) : a.owner (a.first i) = i :=
  (a.head_exists i).choose_spec.1

theorem earliest (e : a.owner u = i) : a.time (a.first i) ≤ a.time u :=
  (a.head_exists i).choose_spec.2 _ e

theorem flow (h : N.arc u v = true) : a.time u ≤ a.time v := by
  by_cases hd : N.IsTreeVertex v
  · exact ((a.clock _ _ h).1 hd).le
  exact ((a.clock _ _ h).2 hd).le

theorem first_reaches (e : a.owner u = i) : follows N a.pick (a.first i) u := by
  rcases a.same_line ((a.first_owner i).trans e.symm) with h|h
  · exact h
  by_cases he : u = a.first i
  · rw [he];exact .refl
  exact ((a.earliest e).not_gt (a.time_ne h he)).elim

theorem incoming (h : N.arc u (a.first i) = true) : a.owner u ≠ i := by
  intro he
  have hp := (a.step_iff h).mp (he.trans (a.first_owner i).symm)
  exact (a.earliest he).not_gt (strict (a:=a) ⟨h,hp⟩)

theorem cross (h : N.arc u v = true) (he : a.owner u ≠ a.owner v) :
    v = a.first (a.owner v) := by
  by_contra hn
  obtain ⟨x,_,hx⟩ := (a.first_reaches (u:=v) rfl).cases_tail.resolve_left hn
  have hu := unique_in (hx.2 ▸ (a.child _ (pos_out hx.1)).2) hx.1 h
  exact he (hu ▸ a.selected hx)

theorem root_first : a.first (a.owner N.root) = N.root := by
  rcases (a.first_reaches (u:=N.root) rfl).cases_tail with e|⟨_,_,hx⟩
  · exact e.symm
  exact (no_root a.valid hx.1 rfl).elim

theorem first_root_iff (i : Fin n) : a.first i = N.root ↔ i = a.owner N.root :=
  ⟨fun e => (a.first_owner i).symm.trans (congrArg a.owner e),fun e => e ▸ a.root_first⟩

theorem hybrid_first (hd : ¬N.IsTreeVertex v) : v = a.first (a.owner v) := by
  rcases (a.first_reaches (u:=v) rfl).cases_tail with e|⟨_,_,hx⟩
  · exact e
  exact (hd (hx.2 ▸ (a.child _ (pos_out hx.1)).2)).elim

theorem fork_of_cross (h : N.arc u v = true) (he : a.owner u ≠ a.owner v) :
    N.IsTreeVertex u := by
  by_contra hd
  have hi := a.valid.2.2.2.2.2.2.1 _ hd
  exact he ((a.step_iff h).mpr (unique_out hi.1 (a.child _ (pos_out h)).1 h))

theorem fork_birth (hd : N.IsTreeVertex u) (ho : 0 < N.outDegree u) :
    ∃ i, N.arc u (a.first i) = true := by
  have h₁ : 1 < (N.children u).card := by
    change 1 < N.outDegree u
    have := a.valid.2.2.2.2.2.1 _ hd
    omega
  obtain ⟨x,hx,_,hy,hne⟩ := one_lt_card.mp h₁
  have aux (v) (hv : v ∈ N.children u) (hn : a.pick u ≠ v) :
      N.arc u (a.first (a.owner v)) = true := by
    have h := mem_children.mp hv
    exact (a.cross h (fun e => hn ((a.step_iff h).mp e))) ▸ h
  by_cases e : a.pick u = x
  · exact ⟨_,aux _ hy (e ▸ hne)⟩
  exact ⟨_,aux _ hx e⟩

theorem incoming_time (h : N.arc u v = true) (g : N.arc w v = true) :
    a.time u = a.time w := by
  by_cases hd : N.IsTreeVertex v
  · rw [unique_in hd h g]
  exact ((a.clock _ _ h).2 hd).trans ((a.clock _ _ g).2 hd).symm

theorem source_exists (i : Fin n) :
    ∃ t, (i = a.owner N.root → t = 0) ∧
    ∀ u, N.arc u (a.first i) = true → t = a.time u + 1 := by
  by_cases hi : i = a.owner N.root
  · refine ⟨0,fun _ => rfl,fun u h => (no_root a.valid h ((a.first_root_iff _).mpr hi)).elim⟩
  obtain ⟨u,h⟩ := parent a.valid.valid (mt (a.first_root_iff _).mp hi)
  exact ⟨a.time u + 1,fun e => (hi e).elim,fun _ g => by rw [a.incoming_time h g]⟩

def born (i : Fin n) := (a.source_exists i).choose

theorem born_root : a.born (a.owner N.root) = 0 := (a.source_exists _).choose_spec.1 rfl

theorem born_arc (h : N.arc u (a.first i) = true) :
    a.born i = a.time u + 1 := (a.source_exists _).choose_spec.2 _ h

theorem born_time (v : N.Vertex) : a.born (a.owner v) ≤ a.time v + 1 ∧
    (N.IsTreeVertex v → a.born (a.owner v) ≤ a.time v) := by
  by_cases hi : a.owner v = a.owner N.root
  · simp [hi,a.born_root]
  obtain ⟨u,h⟩ := parent a.valid.valid (mt (a.first_root_iff _).mp hi)
  have h₁ := a.earliest (u:=v) rfl
  have h₂ := a.flow h
  rw [a.born_arc h]
  refine ⟨by omega,fun hd => ?_⟩
  by_cases e : a.first (a.owner v) = v
  · have := (a.clock _ _ h).1 (e.symm ▸ hd)
    omega
  exact Nat.succ_le_of_lt (lt_of_le_of_lt h₂ (a.time_ne (a.first_reaches rfl) e))

theorem older (h : N.arc u (a.first i) = true) :
    a.born (a.owner u) < a.born i := by
  rw [a.born_arc h]
  exact Nat.lt_succ_of_le ((a.born_time _).2 (a.fork_of_cross h (fun e =>
    a.incoming h (e.trans (a.first_owner _)))))

end Wires

end NetworkNodalBoundsChallenge
