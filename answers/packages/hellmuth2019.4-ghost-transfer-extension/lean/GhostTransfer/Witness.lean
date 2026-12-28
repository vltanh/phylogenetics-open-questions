module

public import GhostTransfer.Last

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S W : Type} [Fintype V] [DecidableEq V] [Fintype S] [Fintype W]
variable {I : Input V S} {N : Host W S} {μ : V → Locus W}

/-- `lem:force` Speciations meeting at a single shared species require distinct entrances to its region. -/
theorem force_sources (d : Diverse I) (ok : N.Endpoints) (faith : ExactSupport I N μ)
    {s : S} {R : Finset V} (w : Witness I s R) : R.card - 1 ≤ N.contribution s := by
  have exits : ∀ u : R, ∃ x, N.path (finish (μ u.val)) x ∧ x ∉ N.sole s ∧
      ∃ y, N.edge x y ∧ y ∈ N.sole s := by
    intro u
    obtain ⟨hs,h⟩ := w.1 u u.property
    have outside : finish (μ u) ∉ N.sole s := by
      intro n
      have unique := (Host.sole_out n).2.2
      obtain ⟨a,b,ha,hb,ne⟩ := d _ hs
      exact ne ((unique a ((faith _ a).mpr ha)).trans (unique b ((faith _ b).mpr hb)).symm)
    obtain ⟨x,y,p,o,e,m⟩ := Host.before_sole ok ((faith _ s).mpr h) outside
    exact ⟨x,p,o,y,e,m⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice exits
  have inj : Function.Injective f := by
    intro u v eq
    have pv := (hf v).1
    rw [← eq] at pv
    obtain ⟨pu,out,y,e,m⟩ := hf u
    apply Subtype.ext
    by_contra ne
    refine out (mem_filter.mpr ⟨(ok.ends _ _ e).1,((Host.sole_out m).2.1).head e,?_⟩)
    intro t ht
    exact w.2 u u.property v v.property ne t
      ((faith _ _).mp (pu.trans ht)) ((faith _ _).mp (pv.trans ht))
  have ds : Disjoint (univ.image f) (N.sole s) := by
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact (hf u).2.1
  have sub : univ.image f ⊆ (N.sole s).biUnion N.prev := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,e,m⟩ := (hf u).2.2
    exact mem_biUnion.mpr ⟨y,m,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  simpa [Finset.card_image_of_injective _ inj] using Host.cut_bound N ok s _ ds sub

/-- `thm:forced` Single-species regions give simultaneous bounds on rank and hybrid count. -/
theorem lower_bound (d : Diverse I) (ok : N.Endpoints) (faith : ExactSupport I N μ)
    (T : Finset S) (R : S → Finset V)
    (w : ∀ s ∈ T, Witness I s (R s)) (big : ∀ s ∈ T, 2 ≤ (R s).card) :
    T.card ≤ N.hybrids.card ∧ (∑ s ∈ T, ((R s).card - 1)) ≤ N.excess := by
  have bound : ∀ s ∈ T, (R s).card - 1 ≤ N.contribution s :=
    fun s hs => force_sources d ok faith (w s hs)
  have each : ∀ s : T, ∃ x, x ∈ N.sole s ∧ 2 ≤ (N.prev x).card := by
    intro s
    have pos : 0 < N.contribution s := lt_of_lt_of_le
      (Nat.sub_pos_of_lt (big s s.property)) (bound s s.property)
    obtain ⟨x,m,hx⟩ := (sum_pos_iff_of_nonneg (fun x _ => Nat.zero_le _)).mp pos
    exact ⟨x,m,by omega⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice each
  have inj : Function.Injective f := by
    intro s t e
    have m := (hf s).1
    rw [e] at m
    exact Subtype.ext (Host.sole_unique m (hf t).1)
  have sub : univ.image f ⊆ N.hybrids := image_subset_iff.mpr fun s _ =>
    mem_filter.mpr ⟨(Host.sole_out (hf s).1).1,(hf s).2⟩
  constructor
  · simpa [card_image_of_injective _ inj] using card_le_card sub
  · have pair : (T : Set S).PairwiseDisjoint N.sole := by
      intro s _ t _ ne
      exact disjoint_left.mpr fun _ m n => ne (Host.sole_unique m n)
    have inside : T.biUnion N.sole ⊆ N.nodes := by
      intro x mx
      obtain ⟨s,_,h⟩ := mem_biUnion.mp mx
      exact (Host.sole_out h).1
    calc
      _ ≤ ∑ s ∈ T, N.contribution s := sum_le_sum bound
      _ = ∑ x ∈ T.biUnion N.sole, ((N.prev x).card - 1) := by rw [sum_biUnion pair];rfl
      _ ≤ N.excess := sum_le_sum_of_subset inside

end
end GhostTransfer
