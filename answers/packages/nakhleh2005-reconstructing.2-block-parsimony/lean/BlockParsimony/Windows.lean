module

public import BlockParsimony.Stripes
public import BlockParsimony.Descent

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V B : Type} {g : Net V} {vs : List V} {P : Partition V B}
variable {k h : ℕ} {q : Survey P g vs} {fixed : V → Prop}
variable {r : Fin h} {t : Fin h → V → B} {v u : V}

theorem floor_key (hc : consistent P g vs q r (t r)) (hv : v ∈ vs)
    (hf : q.depth v = floorAt r (slab r (q.depth v))) :
    shiftKey P g vs q r (t r) v = P.tag v := by
  unfold shiftKey
  split
  · rename_i h₀
    have he := (bounds r (q.depth (P.entry (P.tag v)))).1
    rw [←h₀,←hf] at he
    have hv' := q.origin v hv (Nat.le_antisymm (q.high v hv) he)
    have hz : P.before g (P.tag v) = g.sink ∨
        slab r (q.depth (P.before g (P.tag v))) ≠ slab r (q.depth (P.entry (P.tag v))) := by
      by_cases hm : P.before g (P.tag v) = g.sink
      · exact Or.inl hm
      refine Or.inr fun h' => ?_
      have hh := (bounds r (q.depth (P.before g (P.tag v)))).1
      rw [h',←h₀,←hf] at hh
      have htop := q.top (P.tag v)
      rw [ite_eq_right hm,←hv'] at htop
      omega
    rw [hc.1 v hv,hc.2,ite_eq_left hz]
  · rfl

theorem same_band (hv : v ∈ vs)
    (he : (spaced P g vs q h t).zone r v = (spaced P g vs q h t).zone r u) :
    slab r (q.depth v) = slab r (q.depth u) := by
  have hs := congrArg Prod.snd he
  have hm : v ∈ ((spaced P g vs q h t).zone r v).2 := by
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr hv,rfl⟩
  rw [hs] at hm
  exact (mem_filter.mp hm).2

theorem mem_group {X : Type} {S : Finset V} {f : V → X} {c : X} :
    v ∈ group S f c ↔ v ∈ S ∧ f v = c := mem_filter

variable [Fintype B]

theorem Binary.binary_prev (H : Binary P g vs k fixed) (q : Survey P g vs) (hv : v ∈ vs) :
    (vs.toFinset.filter fun u => q.depth u ≠ 0 ∧ q.prev u = v).card ≤ 2 := by
  let S := vs.toFinset.filter fun u => q.depth u ≠ 0 ∧ q.prev u = v
  have sub : S ⊆ g.near vs.toFinset v := by
    intro u hu
    obtain ⟨hu,h₀,he⟩ := mem_filter.mp hu
    have hh := near_symm hu (q.shorter u (List.mem_toFinset.mp hu) h₀).1
    rwa [he] at hh
  by_cases he : q.depth v = 0
  · have hv' := q.origin v hv (by have := q.high _ hv;omega)
    have hr := q.top (P.tag v)
    rw [←hv',he] at hr
    have hp : P.before g (P.tag v) = g.sink := by
      split at hr
      · assumption
      · omega
    unfold Partition.before at hp
    rw [←hv'] at hp
    have hn : ¬g.retic v := fun h' => H.single (P.tag v) (by rw [←hv'];exact h')
    refine le_trans (card_le_card ?_) (H.upper v hv)
    intro u hu
    rcases mem_union.mp (sub hu) with h|h
    · obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      simp [Net.parents,parent_eq hn true,hp] at h₁
      exact (H.ordered.free (h₁ ▸ List.mem_toFinset.mp h₂)).elim
    · exact h
  · obtain ⟨hp,hd⟩ := q.shorter v hv he
    have hx : q.prev v ∉ S := by
      intro hx
      obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hx
      have hh := (q.shorter _ (List.mem_toFinset.mp h₁) h₂).2
      rw [h₃] at hh
      omega
    have cap := (card_le_card (insert_subset hp sub)).trans (H.degree _ hv)
    rw [card_insert_of_notMem hx] at cap
    exact Nat.le_of_succ_le_succ cap

theorem Binary.zone_size (H : Binary P g vs k fixed)
    (hc : ∀ r, consistent P g vs q r (t r)) (r : Fin h) (c : B × Finset V) :
    (group vs.toFinset ((spaced P g vs q h t).zone r) c).card ≤ 2 * localSize k h := by
  let S := group vs.toFinset ((spaced P g vs q h t).zone r) c
  change S.card ≤ _
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    let n := floorAt r (slab r (q.depth a))
    let d := fun v => q.depth v - n
    have seq (v) (hv : v ∈ S) : floorAt r (slab r (q.depth v)) = n := by
      exact congrArg (floorAt r) (same_band (List.mem_toFinset.mp (mem_group.mp hv).1)
        ((mem_group.mp hv).2.trans (mem_group.mp ha).2.symm))
    have ran (v) (hv : v ∈ S) : n ≤ q.depth v ∧ q.depth v < n+h := by
      rw [←seq v hv];exact bounds r _
    have low (v) (hv : v ∈ S) (hd : d v = 0) : q.depth v = n := by
      have := ran v hv
      dsimp [d] at hd;omega
    have src : (S.filter fun v => d v = 0) ⊆ slice (body P vs c.1) q.depth n := by
      intro v hv
      obtain ⟨hv',hd⟩ := mem_filter.mp hv
      have hu := List.mem_toFinset.mp (mem_group.mp hv').1
      have he := low v hv' hd
      refine mem_filter.mpr ⟨mem_body.mpr ⟨hu,?_⟩,he⟩
      exact (floor_key (hc r) hu (he.trans (seq _ hv').symm)).symm.trans
        (congrArg Prod.fst (mem_group.mp hv').2)
    have card := (card_le_card src).trans (H.slices q c.1 n)
    let L : Layers S (2*k+1) h := {
      depth := d
      shorter := q.prev
      limit := by
        intro v hv
        have := ran _ hv
        dsimp [d];omega
      seeds := by omega
      prev := by
        intro v hv hn
        have hlt : n < q.depth v := Nat.lt_of_sub_ne_zero hn
        have hu := List.mem_toFinset.mp (mem_group.mp hv).1
        obtain ⟨hp,hd⟩ := q.shorter _ hu (by omega)
        have ht := List.mem_toFinset.mp (near_mem hp)
        refine ⟨mem_group.mpr ⟨near_mem hp,?_⟩,?_⟩
        · have hb := lower_stripe r hd (by rwa [seq v hv])
          exact (stripe_eq H.toSplit (hc r) ht hu hp hb).trans (mem_group.mp hv).2
        · dsimp [d]
          omega
      binary := by
        intro u hu
        refine le_trans (card_le_card ?_) (H.binary_prev q (List.mem_toFinset.mp (mem_group.mp hu).1))
        intro v hv
        obtain ⟨hh,hn,hp⟩ := mem_filter.mp hv
        have hlt : n < q.depth v := Nat.lt_of_sub_ne_zero hn
        exact mem_filter.mpr ⟨(mem_group.mp hh).1,by omega,hp⟩ }
    exact L.size.trans_eq (by unfold localSize;ring)
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    omega

theorem Binary.partition (H : Binary P g vs k fixed) (h : ℕ) :
    ∃ p : Plan V (Fin h) (B × Finset V), p.sparse vs.toFinset ∧
      Fit p g vs.toFinset k h := by
  obtain ⟨q⟩ := H.survey
  choose t ht using fun r : Fin h => colouring H.toSplit q r
  exact ⟨spaced P g vs q h t,fun _ _ => boundary_count _ _,secure H.toSplit ht,H.zone_size ht⟩

end
end BlockParsimony
