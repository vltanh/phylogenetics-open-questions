module
public import TernaryTree.Shape
@[expose] public noncomputable section
namespace TernaryTree
open Finset

theorem pick (pool : Family) :
    ∃ m : Family, m ⊆ pool ∧ m.card ≤ 1 ∧
      ∀ s ∈ pool, ∃ u ∈ m, u.card ≤ s.card := by
  by_cases h : pool.Nonempty
  · obtain ⟨a,ha,low⟩ := exists_min_image pool card h
    exact ⟨{a},singleton_subset_iff.mpr ha,by simp,
      fun s hs => ⟨a,mem_singleton_self _,low s hs⟩⟩
  exact ⟨∅,empty_subset _,by simp,fun s hs => False.elim (h ⟨s,hs⟩)⟩

theorem separator (t f bad : Family) (ht : Tree t) (hf : Tree f)
    (red : Reduced t f bad) (d : Block) (dt : d ∈ t) :
    ∃ m : Family, m ⊆ f ∧ m.card ≤ 2 ∧ Hits f d (bad ∪ m) := by
  classical
  obtain ⟨a,ha,ca,ma⟩ := pick (f.filter fun s => d ⊆ s)
  obtain ⟨b,hb,cb,mb⟩ := pick (f.filter fun s => Gap t f s ∧ Cross s d)
  refine ⟨a ∪ b,union_subset (ha.trans (filter_subset _ _)) (hb.trans (filter_subset _ _)),
    (card_union_le a b).trans (by omega),?_⟩
  intro s sf x xs y ys xd yd
  by_cases incl : d ⊆ s
  · obtain ⟨u,ua,small⟩ := ma s (mem_filter.mpr ⟨sf,incl⟩)
    obtain ⟨uf,du⟩ := mem_filter.mp (ha ua)
    refine ⟨u,mem_union_right _ (mem_union_left _ ua),?_,Or.inl (du xd)⟩
    rcases hf s sf u uf with h|h|h
    · exact (eq_of_subset_of_card_le h small).symm.subset
    · exact h
    exact False.elim (notMem_empty x (h ▸ mem_inter.mpr ⟨xs,du xd⟩))
  obtain ⟨z,zd,zs⟩ := not_subset.mp incl
  have cs : Cross s d := ⟨⟨x,xs,xd⟩,⟨y,ys,yd⟩,z,zd,zs⟩
  rcases red s sf with exc|st|gap|force
  · exact ⟨s,mem_union_left _ exc,Subset.rfl,Or.inl xs⟩
  · have v := ht s st d dt
    simp only [Lam,subset_iff,Finset.ext_iff,mem_inter,notMem_empty] at v
    grind
  · obtain ⟨u,ub,small⟩ := mb s (mem_filter.mpr ⟨sf,gap,cs⟩)
    obtain ⟨uf,gu,cu⟩ := mem_filter.mp (hb ub)
    exact ⟨u,mem_union_right _ (mem_union_right _ ub),
      gap_hit t f s u d ht hf dt sf uf gap gu cs cu small x y xs ys xd yd⟩
  obtain ⟨w,wb,sub,hit⟩ := group_hit t f bad s d ht hf dt red force cs x y xs ys xd yd
  exact ⟨w,mem_union_left _ wb,sub,hit⟩

theorem palette (t f bad : Family) (ht : Tree t) (hf : Tree f)
    (bf : bad ⊆ f) (red : Reduced t f bad) (d : Block) (changes : Family)
    (ct : changes ⊆ t) (separates : ∀ x ∈ d, ∀ y, y ∉ d →
      ∃ u ∈ changes, (x ∈ u ∧ y ∉ u) ∨ (y ∈ u ∧ x ∉ u)) :
    ∃ m : Family, m ⊆ f ∧ m.card ≤ bad.card + 2*changes.card ∧ Hits f d m := by
  classical
  have pieces (u : Block) : ∃ a : Family, a ⊆ f ∧ a.card ≤ 2 ∧
      (u ∈ changes → Hits f u (bad ∪ a)) := by
    by_cases h : u ∈ changes
    · obtain ⟨a,ha,ca,hit⟩ := separator t f bad ht hf red u (ct h)
      exact ⟨a,ha,ca,fun _ => hit⟩
    exact ⟨∅,empty_subset _,by simp,fun g => False.elim (h g)⟩
  choose a ha ca hit using pieces
  refine ⟨bad ∪ changes.biUnion a,union_subset bf (biUnion_subset.mpr (fun u _ => ha u)),
    (card_union_le _ _).trans (Nat.add_le_add_left ?_ _),?_⟩
  · exact card_biUnion_le.trans ((sum_le_sum (s := changes) (fun u _ => ca u)).trans
      (by simp [Nat.mul_comm]))
  intro s sf x xs y ys xd yd
  obtain ⟨u,uc,h⟩ := separates x xd y yd
  have sub : bad ∪ a u ⊆ bad ∪ changes.biUnion a := by
    intro w hw
    rcases mem_union.mp hw with b|b
    · exact mem_union_left _ b
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,uc,b⟩)
  rcases h with h|h
  · obtain ⟨w,hw,ws,v⟩ := hit u uc s sf x xs y ys h.1 h.2
    exact ⟨w,sub hw,ws,v⟩
  obtain ⟨w,hw,ws,v⟩ := hit u uc s sf y ys x xs h.1 h.2
  exact ⟨w,sub hw,ws,v.symm⟩

end TernaryTree
