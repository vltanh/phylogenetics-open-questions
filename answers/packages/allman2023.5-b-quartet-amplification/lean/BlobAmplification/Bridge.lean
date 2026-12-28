module

public import BlobAmplification.BranchDefs
public import BlobAmplification.Errors
public import BlobAmplification.Selection

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {β : Type*} [DecidableEq β] {U L R : Finset α} {g : α → β}
    {T : Table α} {B : Finset (Finset α)} {a b c d e : α}

/-- `thm:edge` Crossing rows are counted by the product of eligible branch-pair counts. -/
theorem card_bridgeRows (hd : Disjoint L R) (g : α → β) :
    (bridgeRows L R g).card = (branchPairs L g).card * (branchPairs R g).card := by
  have inv (p) (hp : p ∈ branchPairs L g ×ˢ branchPairs R g) :
      ((p.1 ∪ p.2) ∩ L,(p.1 ∪ p.2) ∩ R) = p := by
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    obtain ⟨h₁,h₂⟩ := slice_pairs hd p
      (mem_product.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hr).1⟩)
    exact Prod.ext h₁ h₂
  unfold bridgeRows
  rw [card_image_of_injOn,card_product]
  intro p hp q hq he
  change p.1 ∪ p.2 = q.1 ∪ q.2 at he
  exact (inv p hp).symm.trans (by rw [he,inv q hq])

theorem branchPairs_iff {q : Finset α} :
    q ∈ branchPairs L g ↔ ∃ a ∈ L, ∃ b ∈ L, g a ≠ g b ∧ q = {a,b} := by
  constructor
  · intro h
    obtain ⟨hp,he⟩ := mem_filter.mp h
    obtain ⟨hs,h2⟩ := mem_powersetCard.mp hp
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp h2
    refine ⟨a,hs (by simp),b,hs (by simp),?_,rfl⟩
    intro eq
    simp [eq] at he
  rintro ⟨a,ha,b,hb,hg,rfl⟩
  have hn : a ≠ b := fun h => hg (congrArg g h)
  simp [branchPairs,mem_powersetCard,insert_subset_iff,ha,hb,hn,hg]

theorem bridgeRows_iff {q : Finset α} :
    q ∈ bridgeRows L R g ↔ ∃ a ∈ L, ∃ b ∈ L, ∃ d ∈ R, ∃ e ∈ R,
      g a ≠ g b ∧ g d ≠ g e ∧ q = {a,b,d,e} := by
  constructor
  · intro h
    obtain ⟨⟨p,r⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hr⟩ := mem_product.mp hp
    obtain ⟨a,ha,b,hb,hab,heq⟩ := branchPairs_iff.mp hp
    obtain ⟨d,hd,e,he,hde,heq'⟩ := branchPairs_iff.mp hr
    refine ⟨a,ha,b,hb,d,hd,e,he,hab,hde,?_⟩
    rw [heq,heq',insert_union,singleton_union]
  rintro ⟨a,ha,b,hb,d,hd,e,he,hab,hde,rfl⟩
  exact mem_image.mpr ⟨({a,b},{d,e}),mem_product.mpr
    ⟨branchPairs_iff.mpr ⟨a,ha,b,hb,hab,rfl⟩,
      branchPairs_iff.mpr ⟨d,hd,e,he,hde,rfl⟩⟩,by simp only [insert_union,singleton_union]⟩

omit [DecidableEq β] in
theorem branch_move (hU : L ∪ R ⊆ U) (hd : Disjoint L R)
    (hC : Closed U T B) (hl : spread L R g B)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hD : d ∈ R) (hE : e ∈ R) (hde : d ≠ e)
    (hab : g a ≠ g b) (hac : g a ≠ g c) (hbc : g b ≠ g c)
    (hq : ({a,b,d,e} : Finset α) ∈ B) :
    ({a,c,d,e} : Finset α) ∈ B := by
  have h₁ : a ≠ b := fun h => hab (congrArg g h)
  have h₂ : a ≠ c := fun h => hac (congrArg g h)
  have h₃ : c ≠ b := fun h => hbc (congrArg g h.symm)
  have hs : ({a,c,b} : Finset α) ⊆ L := by simp [insert_subset_iff,ha,hb,hc]
  have hout (x) (hx : x ∈ R) : x ∉ ({a,c,b} : Finset α) :=
    fun h => disjoint_left.mp hd (hs h) hx
  have hi (x) (hx : x ∈ R) : ({x,a,c,b} : Finset α) ∈ B := by
    convert hl a ha b hb c hc x hx hab hac hbc using 1
    ext
    simp only [mem_insert,mem_singleton,or_left_comm,or_comm]
  apply fan_two (a := a) (b := c) (c := b)
    ⟨h₂,h₁,h₃⟩ (hs.trans (subset_union_left.trans hU)) hC
    (hU (mem_union_right L hD)) (hU (mem_union_right L hE))
    (hout d hD) (hout e hE) hde (hi d hD) (hi e hE) (Or.inl hq)
  exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff],
    (mem_powersetCard.mp (two_two_valid hd ha hc hD hE h₂ hde)).2⟩
theorem branch_replace (hU : L ∪ R ⊆ U) (hd : Disjoint L R)
    (hC : Closed U T B) (hl : spread L R g B) (hn : 3 ≤ (L.image g).card)
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hD : d ∈ R) (hE : e ∈ R) (hde : d ≠ e)
    (hab : g a ≠ g b) (hac : g a ≠ g c)
    (hq : ({a,b,d,e} : Finset α) ∈ B) :
    ({a,c,d,e} : Finset α) ∈ B := by
  by_cases hbc : g b = g c
  · have hns : ¬L.image g ⊆ {g a,g b} := by
      intro hs
      have := card_le_card hs
      simp [hab] at this
      omega
    obtain ⟨t,ht,ht'⟩ := not_subset.mp hns
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    simp only [mem_insert,mem_singleton,not_or] at ht'
    have hax := Ne.symm ht'.1
    have hbx := Ne.symm ht'.2
    have hxc : g x ≠ g c := by rw [← hbc]; exact ht'.2
    have hxq := branch_move hU hd hC hl ha hb hx hD hE hde hab hax hbx hq
    exact branch_move hU hd hC hl ha hx hc hD hE hde hax hac hxc hxq
  exact branch_move hU hd hC hl ha hb hc hD hE hde hab hac hbc hq

theorem switch_branch {x y : α} (hU : L ∪ R ⊆ U) (hd : Disjoint L R)
    (hC : Closed U T B) (hl : spread L R g B) (hn : 3 ≤ (L.image g).card)
    (ha : a ∈ L) (hb : b ∈ L) (hx : x ∈ L) (hy : y ∈ L)
    (hD : d ∈ R) (hE : e ∈ R) (hde : d ≠ e)
    (hab : g a ≠ g b) (hxy : g x ≠ g y)
    (hq : ({a,b,d,e} : Finset α) ∈ B) :
    ({x,y,d,e} : Finset α) ∈ B := by
  by_cases hax : g a = g x
  · have hbx : g b ≠ g x := by rw [← hax]; exact hab.symm
    have h' := branch_replace hU hd hC hl hn hb ha hx hD hE hde hab.symm hbx
      (by rwa [insert_comm b a])
    exact branch_replace hU hd hC hl hn hx hb hy hD hE hde hbx.symm hxy
      (by rwa [insert_comm x b])
  have h' := branch_replace hU hd hC hl hn ha hb hx hD hE hde hab hax hq
  exact branch_replace hU hd hC hl hn hx ha hy hD hE hde (Ne.symm hax) hxy
    (by rwa [insert_comm x a])

/-- `thm:edge` One crossing row in a closed family forces all crossing rows. -/
theorem bridge_erasure (hU : L ∪ R ⊆ U) (hd : Disjoint L R)
    (hC : Closed U T B) (hl : spread L R g B) (hr : spread R L g B)
    (hn : 3 ≤ (L.image g).card) (hm : 3 ≤ (R.image g).card)
    (h : (B ∩ bridgeRows L R g).Nonempty) :
    bridgeRows L R g ⊆ B := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨h₀,h₁⟩ := mem_inter.mp hq
  obtain ⟨a,ha,b,hb,d,hD,e,hE,hab,hde,rfl⟩ := bridgeRows_iff.mp h₁
  intro p hp
  obtain ⟨x,hx,y,hy,u,hu,v,hv,hxy,huv,rfl⟩ := bridgeRows_iff.mp hp
  have h' := switch_branch hU hd hC hl hn ha hb hx hy hD hE
    (fun e => hde (congrArg g e)) hab hxy h₀
  have h'' : ({d,e,x,y} : Finset α) ∈ B := by
    convert h' using 1
    ext
    simp only [mem_insert,mem_singleton,or_left_comm,or_comm]
  have h₃ := switch_branch (show R ∪ L ⊆ U by rwa [union_comm]) hd.symm
    hC hr hm hD hE hu hv hx hy (fun h => hxy (congrArg g h)) hde huv h''
  convert h₃ using 1
  ext
  simp only [mem_insert,mem_singleton,or_left_comm,or_comm]
/-- `thm:edge` The crossing count bounds the output gain even with multiple samples per branch. -/
theorem bridge_loss {S : Finset (Finset α)} {q : Finset α}
    (hU : L ∪ R ⊆ U) (hd : Disjoint L R) (T : Table α)
    (hl : spread L R g S) (hr : spread R L g S)
    (hn : 3 ≤ (L.image g).card) (hm : 3 ≤ (R.image g).card)
    (hs : S ⊆ quartets U) (hc : Disjoint S (bridgeRows L R g))
    (hq : q ∈ bridgeRows L R g) :
    (branchPairs L g).card * (branchPairs R g).card ≤
      (closure U T (insert q S) \ S).card := by
  have hv : q ∈ quartets U := by
    obtain ⟨a,ha,b,hb,d,hD,e,hE,hab,hde,rfl⟩ := bridgeRows_iff.mp hq
    exact quartets_mono hU (two_two_valid hd ha hb hD hE
      (fun h => hab (congrArg g h)) (fun h => hde (congrArg g h)))
  have he := seeds_subset_closure (T := T) (insert_subset hv hs)
  have h₁ : S ⊆ closure U T (insert q S) := fun _ h => he (mem_insert_of_mem h)
  have h₂ := bridge_erasure hU hd (closure_closed U T (insert q S))
    (g := g)
    (fun a ha b hb c hc d hD hab hac hbc => h₁ (hl a ha b hb c hc d hD hab hac hbc))
    (fun a ha b hb c hc d hD hab hac hbc => h₁ (hr a ha b hb c hc d hD hab hac hbc))
    hn hm ⟨q,mem_inter.mpr ⟨he (mem_insert_self _ _),hq⟩⟩
  rw [← card_bridgeRows hd]
  exact card_le_card (fun _ h => mem_sdiff.mpr ⟨h₂ h, fun h' => disjoint_left.mp hc h' h⟩)

end BlobAmplification
