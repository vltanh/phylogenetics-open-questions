import Agglomeration.Defs

namespace Agglomeration
open scoped BigOperators
variable {V : Type*} (G : SimpleGraph V) (rank : V → ℕ)

private theorem descending_after_first (hinj : Function.Injective rank)
    (hlocal : RankLocal G rank) {v w : V} (p : G.Walk v w) :
    ∀ {u : V} (h : G.Adj u v), (p.cons h).IsPath → rank v < rank u →
      (p.cons h).support.IsChain (fun a b => rank b < rank a) := by
  induction p with
  | nil => intro u h hp hs; simpa using hs
  | @cons v z w hvz p ih =>
      intro u huv hp hs
      have htail : (p.cons hvz).IsPath := hp.of_cons
      have hunot : u ∉ (p.cons hvz).support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.2
      have huz : u ≠ z := by
        intro he
        apply hunot
        simp [he]
      have hzv : rank z < rank v := by
        rcases lt_trichotomy (rank z) (rank v) with hlt | heq | hgt
        · exact hlt
        · exact False.elim (hvz.ne (hinj heq.symm))
        · exact False.elim (huz (hlocal v u z huv.symm hvz hs hgt))
      have hc := ih hvz htail hzv
      simpa only [SimpleGraph.Walk.support_cons, List.isChain_cons_cons] using And.intro hs hc

/-- Local rank semantics imply exactly the source paper's path condition. -/
theorem local_implies_path (hinj : Function.Injective rank)
    (hlocal : RankLocal G rank) (r : V) (hmax : ∀ v ≠ r, rank v < rank r) :
    PathDecreasing G rank r := by
  intro v p hp
  cases p with
  | nil => simp
  | @cons r w v hrw p =>
      exact descending_after_first G rank hinj hlocal p hrw hp (hmax w hrw.ne')

/-- On a tree the path definition implies the local rank condition. -/
theorem path_implies_local (hT : G.IsTree) (r : V)
    (hpath : PathDecreasing G rank r) : RankLocal G rank := by
  intro v a b hva hvb hra hrb
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath r v
  have in_support (x : V) (hvx : G.Adj v x) (hrx : rank v < rank x) : x ∈ p.support := by
    by_contra hx
    have hpc := hp.concat hx hvx
    have hc := hpath x (p.concat hvx) hpc
    rw [SimpleGraph.Walk.support_concat] at hc
    have hh := hc.rel_getLast_head_of_append p.support_ne_nil (by simp)
    simp only [SimpleGraph.Walk.getLast_support, List.head_cons] at hh
    omega
  exact (hT.isAcyclic.eq_penultimate_of_adj_end hp hva (in_support a hva hra)).trans
    (hT.isAcyclic.eq_penultimate_of_adj_end hp hvb (in_support b hvb hrb)).symm

/-- Exact source-definition bridge, not a new interpretation of agglomeration. -/
theorem rank_local_iff_path (hT : G.IsTree) (hinj : Function.Injective rank)
    (r : V) (hmax : ∀ v ≠ r, rank v < rank r) :
    RankLocal G rank ↔ PathDecreasing G rank r := by
  exact ⟨fun h => local_implies_path G rank hinj h r hmax,
    path_implies_local G rank hT r⟩

end Agglomeration

namespace Agglomeration
variable {V : Type*} (G : SimpleGraph V) (rank : V → ℕ)

/-- Sorting distinct labels identifies the list condition with the rank condition. -/
theorem localOrder_iff_rank_on (l : List V)
    (hsorted : l.Pairwise (fun a b => rank a < rank b)) :
    LocalOrder G l ↔
      ∀ v ∈ l, ∀ a ∈ l, ∀ b ∈ l,
        G.Adj v a → G.Adj v b → rank v < rank a → rank v < rank b → a = b := by
  revert hsorted
  induction l with
  | nil => intro _; simp [LocalOrder]
  | cons x l ih =>
      intro hsorted
      obtain ⟨hx, hs⟩ := List.pairwise_cons.mp hsorted
      constructor
      · rintro ⟨hhead, htail⟩ v hv a ha b hb hva hvb hra hrb
        have ht := (ih hs).mp htail
        rcases List.mem_cons.mp hv with rfl | hv
        · have ha' : a ∈ l := by
            rcases List.mem_cons.mp ha with he | hm
            · subst a; omega
            · exact hm
          have hb' : b ∈ l := by
            rcases List.mem_cons.mp hb with he | hm
            · subst b; omega
            · exact hm
          exact hhead a ha' b hb' hva hvb
        · have ha' : a ∈ l := by
            rcases List.mem_cons.mp ha with he | hm
            · subst a; have := hx v hv; omega
            · exact hm
          have hb' : b ∈ l := by
            rcases List.mem_cons.mp hb with he | hm
            · subst b; have := hx v hv; omega
            · exact hm
          exact ht v hv a ha' b hb' hva hvb hra hrb
      · intro h
        refine ⟨?_, (ih hs).mpr ?_⟩
        · intro a ha b hb hxa hxb
          exact h x (by simp) a (by simp [ha]) b (by simp [hb]) hxa hxb (hx a ha) (hx b hb)
        · intro v hv a ha b hb hva hvb hra hrb
          exact h v (by simp [hv]) a (by simp [ha]) b (by simp [hb]) hva hvb hra hrb

/-- For a complete increasing rank list, local orders are precisely source orders. -/
theorem sorted_list_iff_source (hT : G.IsTree) (hinj : Function.Injective rank)
    (r : V) (hmax : ∀ v ≠ r, rank v < rank r)
    (l : List V) (hsorted : l.Pairwise (fun a b => rank a < rank b))
    (hfull : ∀ v, v ∈ l) : LocalOrder G l ↔ PathDecreasing G rank r := by
  rw [localOrder_iff_rank_on G rank l hsorted]
  have heq :
      (∀ v ∈ l, ∀ a ∈ l, ∀ b ∈ l,
        G.Adj v a → G.Adj v b → rank v < rank a → rank v < rank b → a = b) ↔
      RankLocal G rank := by
    constructor
    · intro h v a b; exact h v (hfull v) a (hfull a) b (hfull b)
    · intro h v hv a ha b hb; exact h v a b
  rw [heq]
  exact rank_local_iff_path G rank hT hinj r hmax

end Agglomeration
