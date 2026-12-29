module

public import GhostTransfer.ForkClock

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

namespace Forks

omit [DecidableEq S] in
@[simp] theorem next_mem {x y : Socket V S} :
    y ∈ (net I).nexts x ↔ link I x y := by simp [Host.nexts,net]

omit [DecidableEq S] in
@[simp] theorem prev_mem {x y : Socket V S} :
    x ∈ (net I).prev y ↔ link I x y := by simp [Host.prev,net]

omit [DecidableEq S] in
theorem plant_in : (net I).prev .plant = ∅ := by ext; simp [link]
omit [DecidableEq S] in
theorem crown_in : (net I).prev .crown = {.plant} := by ext; simp [link]
omit [DecidableEq S] in
theorem gene_in (v : V) : (net I).prev (.gene v) = {attach I v} := by ext; simp [link]
omit [DecidableEq S] in
theorem tip_in (s : S) : (net I).prev (.tip s) = {.lower s} := by ext; simp [link]

omit [DecidableEq S] in
theorem plant_out : (net I).nexts .plant = {.crown} := by
  ext x
  cases x <;> simp [link,eq_comm (a := Socket.plant)]

omit [DecidableEq S] in
theorem upper_out (s : S) : (net I).nexts (.upper s) = {.lower s} := by
  ext x
  cases x <;> simp [link,eq_comm (a := Socket.upper s)]

omit [DecidableEq S] in
theorem lower_out (s : S) : (net I).nexts (.lower s) = {.tip s} := by
  ext x
  cases x <;> simp [link,eq_comm (a := Socket.lower s)]

omit [DecidableEq S] in
theorem tip_out (s : S) : (net I).nexts (.tip s) = ∅ := by
  ext x
  cases x <;> simp [link,eq_comm (a := Socket.tip s)]

omit [DecidableEq S] in
theorem crown_out : 2 ≤ ((net I).nexts .crown).card := by
  obtain ⟨s,_⟩ := support_nonempty I I.root
  refine one_lt_card.mpr ⟨.gene I.root,(next_mem I).mpr ?_,.upper s,(next_mem I).mpr (.inl rfl),by simp⟩
  exact (attach_top I (.inl rfl)).symm

omit [DecidableEq S] in
theorem upper_in (s : S) : 2 ≤ ((net I).prev (.upper s)).card := by
  obtain ⟨v,l,e⟩ := I.species_surjective s
  exact one_lt_card.mpr ⟨.crown,(prev_mem I).mpr (.inl rfl),.gene v,
    (prev_mem I).mpr (.inr ⟨v,rfl,.inl ⟨l,e⟩⟩),by simp⟩

omit [DecidableEq S] in
theorem lower_in (s : S) : 2 ≤ ((net I).prev (.lower s)).card := by
  obtain ⟨v,l,e⟩ := I.species_surjective s
  exact one_lt_card.mpr ⟨.upper s,(prev_mem I).mpr (.inl rfl),.gene v,
    (prev_mem I).mpr (.inr ⟨v,rfl,l,e⟩),by simp⟩

omit [Fintype S] [DecidableEq S] in
theorem vertical_children {u : V} (l : I.event u ≠ .leaf) (t : I.event u ≠ .transfer) :
    ∃ v w, VEdge I u v ∧ VEdge I u w ∧ v ≠ w := by
  have clear : ∀ v, I.parent v = u → I.crossed v = false := by
    intro v e
    cases h : I.crossed v
    · rfl
    · exact (t (e ▸ I.transfer_source _ h)).elim
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp (I.branching u l)
  obtain ⟨n,p⟩ := (mem_filter.mp hv).2
  obtain ⟨m,q⟩ := (mem_filter.mp hw).2
  exact ⟨v,w,⟨n,p,clear _ p⟩,⟨m,q,clear _ q⟩,ne⟩

omit [DecidableEq S] in
theorem vertical_link {u v : V} (e : VEdge I u v) : link I (.gene u) (.gene v) :=
  ((attach_gene I).mpr e).symm

omit [DecidableEq S] in
theorem gene_out (u : V) : 2 ≤ ((net I).nexts (.gene u)).card := by
  by_cases l : I.event u = .leaf
  · exact one_lt_card.mpr ⟨.upper (I.species u),(next_mem I).mpr (.inr ⟨u,rfl,.inl ⟨l,rfl⟩⟩),
      .lower (I.species u),(next_mem I).mpr (.inr ⟨u,rfl,l,rfl⟩),by simp⟩
  by_cases t : I.event u = .transfer
  · obtain ⟨v,hv⟩ := vertical_some I u l
    exact one_lt_card.mpr ⟨.gene v,(next_mem I).mpr (vertical_link I hv),
      .upper (guide I u),(next_mem I).mpr (.inr ⟨u,rfl,.inr ⟨t,rfl⟩⟩),by simp⟩
  obtain ⟨v,w,hv,hw,ne⟩ := vertical_children I l t
  exact one_lt_card.mpr ⟨.gene v,(next_mem I).mpr (vertical_link I hv),
    .gene w,(next_mem I).mpr (vertical_link I hw),by simpa⟩

omit [DecidableEq S] in
theorem reached_gene (v : V) : (net I).path .plant (.gene v) := by
  by_cases hv : Top I v
  · exact (Relation.ReflTransGen.single (show (net I).edge .plant .crown from rfl)).tail (attach_top I hv).symm
  · have ne : v ≠ I.root := fun h => hv (.inl h)
    exact (reached_gene (I.parent v)).tail (by change _ = attach I v; simp [attach,hv])
termination_by I.depth v
decreasing_by exact I.parent_depth v ne

omit [DecidableEq S] in
theorem reached (x : Socket V S) : (net I).path .plant x := by
  have a : (net I).path .plant .crown := .single rfl
  have b : ∀ s, (net I).path .plant (.upper s) := fun _ => a.tail (.inl rfl)
  have c : ∀ s, (net I).path .plant (.lower s) := fun s => (b s).tail (.inl rfl)
  cases x with
  | plant => exact .refl
  | crown => exact a
  | gene v => exact reached_gene I v
  | upper s => exact b s
  | lower s => exact c s
  | tip s => exact (c s).tail rfl

omit [DecidableEq S] in
theorem acyclic (x : Socket V S) : ¬ Relation.TransGen (net I).edge x x := by
  have aux : ∀ {u v}, Relation.TransGen (net I).edge u v → (net I).day u < (net I).day v := by
    intro u v h
    induction h with
    | single e => exact rising I _ _ e
    | tail _ e ih => exact ih.trans (rising I _ _ e)
  exact fun e => lt_irrefl _ (aux e)

omit [DecidableEq S] in
/-- `lem:forkhost` The two hybrids per species give a simple planted network. -/
theorem standard (hs : 2 ≤ Fintype.card S) : (net I).Standard where
  species_count := hs
  ends := fun x y _ => ⟨mem_univ x,mem_univ y⟩
  acyclic := acyclic I
  reachable := fun x _ => reached I x
  dates := rising I
  root := ⟨mem_univ _,plant_in I⟩
  stem := ⟨.crown,plant_out I, by rw [crown_in,card_singleton],crown_out I⟩
  labels := fun _ _ e => Socket.tip.inj e
  tips := fun s => ⟨mem_univ _,by change ((net I).prev (.tip s)).card = _; rw [tip_in,card_singleton],tip_out I s⟩
  internal := by
    intro x _ hp ht
    cases x with
    | plant => exact (hp rfl).elim
    | crown => exact .inl ⟨by rw [crown_in,card_singleton],crown_out I⟩
    | gene v => exact .inl ⟨by rw [gene_in,card_singleton],gene_out I v⟩
    | upper s => exact .inr ⟨upper_in I s,by rw [upper_out,card_singleton]⟩
    | lower s => exact .inr ⟨lower_in I s,by rw [lower_out,card_singleton]⟩
    | tip s => exact (ht s rfl).elim

end Forks

end
end GhostTransfer
