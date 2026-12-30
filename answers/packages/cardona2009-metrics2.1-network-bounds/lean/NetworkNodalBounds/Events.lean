module

public import NetworkNodalBounds.Lines
public import NetworkNodalBounds.Decoded

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

namespace Wires
variable (a : Wires N)

def prior (t : ℕ) := univ.filter (fun i => a.born i < t)

theorem prior_lt {r t : ℕ} (h : r < t) (e : a.born i = r) :
    (a.prior r).card < (a.prior t).card := by
  apply card_lt_card
  refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hj).2 h⟩,?_⟩
  intro hs
  have hi : i ∈ a.prior t := mem_filter.mpr ⟨mem_univ _,by rw [e];exact h⟩
  exact e.not_lt (mem_filter.mp (hs hi)).2

def rank (i : Fin n) : Fin n :=
  ⟨(a.prior (a.born i)).card,by
    refine lt_of_lt_of_eq ?_ ((card_univ (α:=Fin n)).trans (Fintype.card_fin n))
    apply card_lt_card
    exact ⟨subset_univ _,fun hs => (lt_irrefl _) (mem_filter.mp (hs (mem_univ i))).2⟩⟩

def encode : Program n where
  root := a.owner N.root
  born := a.rank
  feed i j := decide (∃ u, a.owner u = i ∧ N.arc u (a.first j) = true)

theorem feed (i j : Fin n) : a.encode.feed i j = true ↔
    ∃ u, a.owner u = i ∧ N.arc u (a.first j) = true := by simp [encode]

theorem legal : a.encode.Legal := by
  refine ⟨?_,?_,?_⟩
  · change (a.prior (a.born (a.owner N.root))).card = 0
    simp [a.born_root,prior]
  · intro x y h
    obtain ⟨v,rfl,hv⟩ := (a.feed _ _).mp h
    exact a.prior_lt (a.older hv) rfl
  · intro x hx
    obtain ⟨u,h⟩ := parent a.valid.valid (mt (a.first_root_iff x).mp hx)
    exact ⟨_,(a.feed _ _).mpr ⟨_,rfl,h⟩⟩

def plan : Plan n := ⟨a.encode,a.legal⟩

theorem hybrid_born (h : ¬N.IsTreeVertex v) : a.born (a.owner v) = a.time v + 1 := by
  have hr : v ≠ N.root := by
    intro e
    apply h
    rw [e]
    exact le_of_eq_of_le a.valid.1 (by decide)
  obtain ⟨u,hu⟩ := parent a.valid.valid hr
  rw [← (a.clock _ _ hu).2 h]
  apply a.born_arc
  rw [← a.hybrid_first h]
  exact hu

theorem realised (h : 0 < N.outDegree u) : ∃ i, a.born i = a.time u + 1 := by
  by_cases hd : N.IsTreeVertex u
  · obtain ⟨i,hi⟩ := a.fork_birth hd h
    exact ⟨_,a.born_arc hi⟩
  exact ⟨_,a.hybrid_born hd⟩

def slot (x : N.Vertex) := if N.outDegree x = 0 then n else (a.prior (a.time x + 1)).card

theorem slot_lt (h : 0 < N.outDegree u) : a.slot u < n := by
  obtain ⟨i,hi⟩ := a.realised h
  rw [slot,ite_eq_right h.ne',← hi]
  exact (a.rank i).isLt

theorem slot_le (x : N.Vertex) : a.slot x ≤ n := by
  rcases Nat.eq_zero_or_pos (N.outDegree x) with h|h
  · simp [slot,h]
  exact (a.slot_lt h).le

theorem parent_rank (h : N.arc u (a.first i) = true) : (a.rank i).val = a.slot u := by
  simp [rank,slot,(pos_out h).ne',a.born_arc h]

theorem step (h : thread N a.pick u v) : a.slot u < a.slot v := by
  rcases Nat.eq_zero_or_pos (N.outDegree v) with hv|hv
  · simpa [slot,hv,(pos_out h.1).ne'] using a.slot_lt (pos_out h.1)
  obtain ⟨i,hi⟩ := a.realised (pos_out h.1)
  rw [slot,ite_eq_right (pos_out h.1).ne',slot,ite_eq_right hv.ne']
  exact a.prior_lt (Nat.succ_lt_succ (strict h)) hi

theorem slot_step (h : follows N a.pick u v) (he : u ≠ v) : a.slot u < a.slot v := by
  obtain ⟨x,hx,hf⟩ := h.cases_head.resolve_left he
  have hh : a.slot x ≤ a.slot v := by
    clear h he hx
    induction hf with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (a.step e).le
  exact (a.step hx).trans_le hh

theorem identical (e : a.owner u = a.owner v) (ht : a.slot u = a.slot v) : u = v := by
  by_contra hn
  rcases a.same_line e with h|h
  · exact (a.slot_step h hn).ne ht
  exact (a.slot_step h (Ne.symm hn)).ne ht.symm

theorem merge (h : ¬N.IsTreeVertex v) : a.encode.merge (a.owner v) := by
  have hh : 1 < (N.parents v).card := lt_of_not_ge h
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hh
  have he := mem_parents.mp hx
  have hf := mem_parents.mp hy
  have eq := a.hybrid_first h
  refine ⟨a.owner x,a.owner y,(a.feed _ _).mpr ⟨x,rfl,?_⟩,(a.feed _ _).mpr ⟨y,rfl,?_⟩,?_⟩
  · rw [← eq];exact he
  · rw [← eq];exact hf
  exact fun h => hne (a.line_eq h (a.incoming_time he hf))

theorem merge_origin (h : a.encode.merge i) : ¬N.IsTreeVertex (a.first i) := by
  obtain ⟨j,k,hj,hk,hne⟩ := h
  obtain ⟨x,rfl,hx⟩ := (a.feed _ _).mp hj
  obtain ⟨y,rfl,hy⟩ := (a.feed _ _).mp hk
  exact fun hd => hne (congrArg a.owner (unique_in hd hx hy))

theorem exhibits (v : N.Vertex) : a.encode.live
    (a.owner v,⟨a.slot v,Nat.lt_succ_of_le (a.slot_le _)⟩) := by
  rcases Nat.eq_zero_or_pos (N.outDegree v) with hv|hv
  · exact Or.inl (by simp [slot,hv])
  right
  by_cases h : N.IsTreeVertex v
  · obtain ⟨i,hi⟩ := a.fork_birth h hv
    exact Or.inl ⟨i,(a.feed _ _).mpr ⟨v,rfl,hi⟩,a.parent_rank hi⟩
  exact Or.inr ⟨a.merge h,by simp [encode,rank,slot,hv.ne',a.hybrid_born h]⟩

def post (u : N.Vertex) : a.plan.Port :=
  ⟨_,a.exhibits u⟩

theorem post_line (u) : a.plan.line (a.post u) = a.owner u := rfl

theorem post_tick (u) : a.plan.tick (a.post u) = a.slot u := rfl

theorem post_inj : Function.Injective a.post := fun _ _ he =>
  a.identical (congrArg a.plan.line he) (congrArg a.plan.tick he)

theorem post_tip (i) : a.post (N.label i) = a.plan.tip i :=
  a.plan.eq (a.label i) (by rw [a.post_tick,a.plan.tick_tip,slot,ite_eq_left (leaf_out a.valid i)])

theorem post_surj : Function.Surjective a.post := by
  intro x
  rcases x.property with h|h|⟨h,he⟩
  · exact ⟨_,(a.post_tip (a.plan.line x)).trans (a.plan.eq rfl h.symm)⟩
  · obtain ⟨j,hj,ht⟩ := h
    obtain ⟨u,hu,hx⟩ := (a.feed _ _).mp hj
    exact ⟨u,a.plan.eq hu ((a.parent_rank hx).symm.trans ht)⟩
  have h' := a.merge_origin h
  refine ⟨a.first (a.plan.line x),a.plan.eq (a.first_owner _) ?_⟩
  have hh := a.hybrid_born h'
  rw [a.first_owner] at hh
  rw [a.post_tick,slot,ite_eq_right (show N.outDegree _ ≠ 0 from
    (a.valid.2.2.2.2.2.2.1 _ h').1.trans_ne (by decide)),← hh]
  exact he

end Wires

end NetworkNodalBoundsChallenge
