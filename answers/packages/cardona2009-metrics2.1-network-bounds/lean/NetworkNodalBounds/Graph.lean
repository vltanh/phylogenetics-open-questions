module

public import NetworkNodalBounds.Paths

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

namespace Network

def before (N : Network n) (x : N.Vertex) := univ.filter (fun u => N.Reaches u x)
def parents (N : Network n) (x : N.Vertex) := univ.filter (fun u => N.arc u x = true)
def children (N : Network n) (x : N.Vertex) := univ.filter (fun u => N.arc x u = true)

@[simp] theorem mem_before : u ∈ N.before v ↔ N.Reaches u v := by simp [before]
@[simp] theorem mem_parents : u ∈ N.parents v ↔ N.arc u v = true := by simp [parents]
@[simp] theorem mem_children : u ∈ N.children v ↔ N.arc v u = true := by simp [children]

theorem rank_lt (h : N.Valid) (hr : N.Reaches u v) (hn : u ≠ v) :
    (N.before u).card < (N.before v).card := by
  apply card_lt_card
  refine ⟨fun x hx => mem_before.mpr (reaches_trans (mem_before.mp hx) hr),fun hd => ?_⟩
  exact hn (reaches_antisymm h hr (mem_before.mp (hd (mem_before.mpr (reaches_self v)))))

theorem edge_lt (h : N.Valid) (hr : N.arc u v = true) :
    (N.before u).card < (N.before v).card :=
  rank_lt h (edge_reaches hr) (fun he => no_loop h (he ▸ hr))

theorem pos_in (a : N.arc u v = true) : 0 < N.inDegree v :=
  card_pos.mpr (show (N.parents v).Nonempty from ⟨u,mem_parents.mpr a⟩)

theorem pos_out (a : N.arc u v = true) : 0 < N.outDegree u :=
  card_pos.mpr (show (N.children u).Nonempty from ⟨v,mem_children.mpr a⟩)

theorem unique_in (h : N.IsTreeVertex v) (a : N.arc u v = true)
    (b : N.arc w v = true) : u = w :=
  (card_le_one (s:=N.parents v)).mp h _ (mem_parents.mpr a) _ (mem_parents.mpr b)

theorem unique_out (h : N.outDegree u = 1) (a : N.arc u v = true)
    (b : N.arc u w = true) : v = w :=
  (card_le_one (s:=N.children u)).mp h.le _ (mem_children.mpr a) _ (mem_children.mpr b)

theorem no_root (h : N.IsTCTC) (a : N.arc u v = true) : v ≠ N.root :=
  fun e => (pos_in a).ne' (e.symm ▸ h.1)

theorem parent (h : N.Valid) (he : v ≠ N.root) : ∃ u, N.arc u v = true := by
  obtain ⟨_,hp⟩ := h.1 v
  rcases last_edge hp with h | ⟨u,_,hu,_⟩
  · exact (he h.1.symm).elim
  exact ⟨u,hu⟩

theorem leaf_out (h : N.IsTCTC) (i : Fin n) : N.outDegree (N.label i) = 0 :=
  (h.2.2.2.2.1 _).mpr ⟨_,rfl⟩

theorem dead (hd : N.outDegree u = 0) (hr : N.Reaches u v) : u = v := by
  obtain ⟨p,hp⟩ := hr
  rcases first_edge hp with h | ⟨_,a,_⟩
  · exact h.1
  exact ((pos_out a).ne' hd).elim

theorem length_pos {p : List N.Vertex} (hp : N.IsPath u v p) : 0 < p.length := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hp.1
  simp

theorem length_weight (f : N.Vertex → ℕ)
    (step : ∀ a b, N.arc a b = true → f a < f b) {p : List N.Vertex}
    (hp : N.IsPath u v p) : f u + p.length ≤ f v + 1 := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hp.1
  induction t generalizing u with
  | nil =>
    rw [show u = v from Option.some.inj hp.2.1]
    simp
  | cons a t ih =>
    have hc := List.isChain_cons_cons.mp hp.chain
    have hi := ih (u:=a) ⟨rfl,by simpa using hp.2.1,(chain_iff _).mp hc.2⟩
    have := step _ _ hc.1
    simp only [List.length_cons] at *
    omega

theorem depth_le (h : N.Valid) (i : Fin n)
    (f : N.Vertex → ℕ) (step : ∀ a b, N.arc a b = true → f a < f b) :
    N.depth i + f N.root ≤ f (N.label i) := by
  let s := {d : ℕ | ∃ p, N.IsPath N.root (N.label i) p ∧ d = p.length - 1}
  have main : ∀ d ∈ s, d + f N.root ≤ f (N.label i) := by
    rintro _ ⟨p,hp,rfl⟩
    have := length_weight f step hp
    have := length_pos hp
    omega
  obtain ⟨p,hp⟩ := h.1 (N.label i)
  have hs : s.Nonempty := ⟨_,p,hp,rfl⟩
  have hb : BddAbove s := ⟨f (N.label i), fun d hd => by have := main d hd;omega⟩
  exact main _ (Nat.sSup_mem hs hb)

theorem split_entry (h : N.Valid) (i j : Fin n) : ∃ v p, N.IsLCSA i j v ∧
    N.IsPath v (N.label i) p ∧ N.split i j = p.length - 1 := by
  have hr : N.IsCommonSemistrict i j N.root :=
    ⟨h.1 _,h.1 _,Or.inl ⟨h.1 _,dominates_root _⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image (univ.filter (N.IsCommonSemistrict i j))
    (fun u => (N.before u).card) ⟨_,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  have hc := (mem_filter.mp hv).2
  have hl : N.IsLCSA i j v := by
    refine ⟨hc,fun w hw => ?_⟩
    have comp : N.Reaches w v ∨ N.Reaches v w := by
      rcases hc.2.2 with ht|ht
      · exact comparable_from_dominated_descendant h hw.1 ht.2
      exact comparable_from_dominated_descendant h hw.2.1 ht.2
    rcases comp with a|a
    · exact a
    by_cases e : v = w
    · rw [e];exact reaches_self _
    exact ((rank_lt h a e).not_ge (hm w (mem_filter.mpr ⟨mem_univ _,hw⟩))).elim
  obtain ⟨p,hp⟩ := hc.1
  exact Nat.sInf_mem (s:={d : ℕ | ∃ u p, N.IsLCSA i j u ∧
    N.IsPath u (N.label i) p ∧ d = p.length - 1}) ⟨_,v,p,hl,hp,rfl⟩

theorem split_le (h : N.Valid) (i j : Fin n) : N.split i j ≤ N.depth i := by
  obtain ⟨v,p,_,hp,e⟩ := split_entry h i j
  obtain ⟨q,hq⟩ := h.1 v
  obtain ⟨r,hr,hl,_⟩ := path_join hq hp
  have he : r.length - 1 ≤ N.depth i := by
    apply le_csSup _ (show r.length - 1 ∈ {d : ℕ | ∃ p, N.IsPath N.root (N.label i) p ∧
      d = p.length - 1} from ⟨_,hr,rfl⟩)
    refine ⟨(N.before (N.label i)).card,?_⟩
    rintro d ⟨s,hs,rfl⟩
    have := length_weight (fun v => (N.before v).card) (fun _ _ => edge_lt h) hs
    omega
  have := length_pos hq
  omega

theorem split_pos (h : N.IsTCTC) (hne : i ≠ j) : 0 < N.split i j := by
  obtain ⟨v,p,hv,hp,e⟩ := split_entry h.valid i j
  rcases first_edge hp with ha|⟨_,_,_⟩
  · have : N.label i = N.label j := dead (leaf_out h i) (ha.1 ▸ hv.1.2.1)
    exact (hne (h.2.2.2.1 this)).elim
  have hn : p.length ≠ 1 := by
    obtain ⟨q,rfl⟩ := List.head?_eq_some_iff.mp hp.1
    intro hq
    simp at hq
    subst q
    have he : v = N.label i := Option.some.inj hp.2.1
    exact hne (h.2.2.2.1 (dead (leaf_out h i) (he ▸ hv.1.2.1)))
  have := length_pos hp
  omega

end Network

end NetworkNodalBoundsChallenge
