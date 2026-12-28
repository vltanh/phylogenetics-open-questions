module

public import TripartitionFibres.Schedule

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
open Network
variable {n : ℕ} {G H K : Network n}
namespace Schedule

variable (s : Schedule G) {e : G.Vertex ≃ H.Vertex} {x y z : G.Vertex}

def nextAt (s : Schedule G) {H : Network n} (e : G.Vertex ≃ H.Vertex)
    (x z : G.Vertex) : Prop :=
  z ∈ s.eligible x ∧ s.rank z < s.rank x ∧
  H.cluster (e x) = H.cluster (e z) ∧ H.reaches (e x) (e z) ∧
    ∀ y, s.rank y < s.rank x → H.cluster (e y) = H.cluster (e x) →
      y ∉ G.retics → H.reaches (e x) (e y) → H.reaches (e z) (e y)

theorem before_main (a : Skeleton G H e) (hx : x ∈ G.senders) :
    H.reaches (e x) (e (s.main x)) ∧ e x ≠ e (s.main x) := by
  have hb := a.short (s.pass x hx)
  obtain ⟨v,hv,hn,c⟩ := hb.later a.right.valid
  have hc := a.primary (mem_retics.mpr ((s.pass x hx).inD s.valid)) (s.primary x hx)
  rw [← hb.single a.right c hc]
  exact ⟨hv,hn⟩

theorem rank_positive (hx : x ∈ G.senders) : 0 < s.rank x :=
  Nat.pos_of_ne_zero fun hh => (s.zero _).mp hh hx

theorem feasible (a : Skeleton G H e) (hx : x ∈ G.senders) (hy : y ∉ G.retics)
    (hr : s.rank y < s.rank x) (hc : H.cluster (e y) = H.cluster (e x)) :
    y ∈ s.eligible x := by
  by_cases hs : y ∈ G.senders
  · exact mem_union_right _ (mem_filter.mpr ⟨hs,hr⟩)
  have hya := (ends_iff s.valid).mpr ⟨hy,hs⟩
  obtain ⟨hy',he⟩ := a.anchor hya
  have ha := (mem_forks.mp (s.main_fork hx)).1
  have hb := (s.before_main a hx).1
  have hc' : G.cluster (s.main x) ⊆ G.cluster y := by
    unfold cluster at hc ⊢
    rw [(a.anchor ha).2,he,hc]
    exact reaches_cluster_subset hb
  have ho : 0 < G.outDegree y := by
    by_contra hn
    obtain ⟨i,rfl⟩ := (binary_pos s.valid _).mp (Nat.eq_zero_of_not_pos hn)
    have hm := s.main_fork hx
    have hu : G.reaches (G.leaf i) (s.main x) :=
      (visible_comparable s.valid.valid (visible s.valid _) hc').resolve_right (by
        intro h'
        have ec := Subset.antisymm hc' (reaches_cluster_subset h')
        have eq := ends.unique s.valid ha (ends.leaf _ _) ec
        exact (mem_forks.mp hm).2.ne' (eq.symm ▸ leaf_out s.valid i))
    have eq := tip_dead (leaf_out s.valid i) hu
    exact (mem_forks.mp hm).2.ne' (eq ▸ leaf_out s.valid i)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_forks.mpr ⟨hya,ho⟩,hc'⟩)

theorem next_exists (a : Skeleton G H e) (hx : x ∈ G.senders) :
    ∃ z : ↥(s.eligible x), s.nextAt e x z := by
  let P := fun y => s.rank y < s.rank x ∧ H.cluster (e y) = H.cluster (e x) ∧
    y ∉ G.retics ∧ H.reaches (e x) (e y)
  have hP : (univ.filter P).Nonempty := by
    obtain ⟨v,hv,he⟩ := chain_end a.right (e x)
    obtain ⟨w,rfl⟩ := e.surjective v
    have hw := (a.symm.anchor hv).1
    rw [Equiv.symm_apply_apply] at hw
    obtain ⟨hwr,hws⟩ := (ends_iff s.valid).mp hw
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,by rw [(s.zero w).mpr hws];exact s.rank_positive hx,
      he,hwr,hv _ he.symm⟩⟩
  obtain ⟨z,hz,hm⟩ := exists_min_image _ (fun v => (H.anc (e v)).card) hP
  obtain ⟨_,hr,hc,hd,ht⟩ := mem_filter.mp hz
  have hu := s.feasible a hx hd hr hc
  refine ⟨⟨z,hu⟩,hu,hr,hc.symm,ht,fun y h₁ h₂ h₃ h₄ => ?_⟩
  change H.reaches (e z) (e y)
  rcases visible_comparable a.right.valid (visible a.right (e y))
      (h₂.trans hc.symm).le with hh | hh
  · exact hh
  by_cases ee : e y = e z
  · rw [ee]
    exact reaches_self _
  exact ((anc_lt a.right.valid hh ee).not_ge
    (hm y (mem_filter.mpr ⟨mem_univ _,h₁,h₂,h₃,h₄⟩))).elim

def Code (s : Schedule G) := (x : ↥G.senders) → ↥(s.eligible x.val)

def Records (s : Schedule G) {H : Network n} (e : G.Vertex ≃ H.Vertex) (q : s.Code) :=
  ∀ x, s.nextAt e x.val (q x).val

theorem code_exists (a : Skeleton G H e) : ∃ q, s.Records e q := by
  choose f hf using fun x : ↥G.senders => s.next_exists a x.property
  exact ⟨f,hf⟩

variable {s} {g : G.Vertex ≃ K.Vertex} {q : s.Code}

theorem records_cluster (a : Skeleton G H e) (b : Skeleton G K g)
    (he : s.Records e q) (hg : s.Records g q) (x : G.Vertex) :
    H.cluster (e x) = K.cluster (g x) := by
  induction x using WellFounded.induction (measure s.rank).wf with
  | h x ih =>
    by_cases hs : x ∈ G.senders
    · let y : ↥G.senders := ⟨x,hs⟩
      exact (he y).2.2.1.trans ((ih (q y).val (he y).2.1).trans (hg y).2.2.1.symm)
    by_cases hr : x ∈ G.retics
    · exact congrArg Prod.fst ((a.retic hr).2.symm.trans (b.retic hr).2)
    have ha := (ends_iff s.valid).mpr ⟨hr,hs⟩
    exact congrArg Prod.fst ((a.anchor ha).2.symm.trans (b.anchor ha).2)

theorem shorter (a : Skeleton G H e) (he : s.Records e q) (w : ↥G.senders)
    (hx : s.rank x < s.rank w.val) (hc : H.cluster (e x) = H.cluster (e w.val)) :
    H.reaches (e x) (e w.val) ↔ x ≠ (q w).val ∧ H.reaches (e x) (e (q w).val) := by
  have hw := he w
  have hn : e w.val ≠ e (q w).val := e.injective.ne (fun eq =>
    hw.2.1.ne (congrArg s.rank eq.symm))
  constructor
  · intro hr
    exact ⟨fun eq => hn (reaches_antisymm a.right.valid hw.2.2.2.1 (eq ▸ hr)),
      reaches_trans hr hw.2.2.2.1⟩
  rintro ⟨hne,hr⟩
  rcases visible_comparable a.right.valid (visible a.right _) hc.ge with h | h
  · exact h
  have ht : x ∉ G.retics := by
    intro h'
    have hi := (a.retic h').1
    have hu : e w.val ≠ e x := e.injective.ne (fun eq => hx.ne (congrArg s.rank eq.symm))
    have := same_cluster_ordinary a.right h hu hc.symm
    have := mem_retics.mp hi
    omega
  exact (hne (e.injective (reaches_antisymm a.right.valid hr (hw.2.2.2.2 x hx hc ht h)))).elim

end Schedule

namespace Schedule
variable {s : Schedule G} {e : G.Vertex ≃ H.Vertex} {g : G.Vertex ≃ K.Vertex} {q : s.Code}

theorem records_order (a : Skeleton G H e) (b : Skeleton G K g)
    (he : s.Records e q) (hg : s.Records g q) (x y : G.Vertex) :
    H.reaches (e x) (e y) ↔ K.reaches (g x) (g y) := by
  have hc := records_cluster a b he hg
  suffices ∀ m : ℕ, ∀ u v : G.Vertex, s.rank u + s.rank v ≤ m →
      (H.reaches (e u) (e v) ↔ K.reaches (g u) (g v)) from this _ x y le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v hm
    by_cases eq : u = v
    · subst v
      exact iff_of_true (reaches_self _) (reaches_self _)
    by_cases ec : H.cluster (e u) = H.cluster (e v)
    · have ed : K.cluster (g u) = K.cluster (g v) := (hc u).symm.trans (ec.trans (hc v))
      rcases lt_trichotomy (s.rank u) (s.rank v) with hx | hx | hx
      · have hs : v ∈ G.senders :=
          by_contradiction fun hn => ((s.zero v).mpr hn).symm.not_lt (lt_of_le_of_lt (Nat.zero_le _) hx)
        let w : ↥G.senders := ⟨v,hs⟩
        have hl : s.rank (q w).val < s.rank v := (he w).2.1
        rw [shorter a he w hx ec,shorter b hg w hx ed]
        exact and_congr_right fun _ => ih _ (by omega : s.rank u + s.rank (q w).val < m)
          u (q w).val le_rfl
      · have hs : u ∉ G.senders := by
          intro hu
          have hv : v ∈ G.senders := by
            by_contra hn
            exact (s.rank_positive hu).ne' (hx.trans ((s.zero v).mpr hn))
          exact eq (s.injective hu hv hx)
        by_cases hu : u ∈ G.retics
        · have dir {T : Network n} {f : G.Vertex ≃ T.Vertex} (z : Skeleton G T f)
              (ee : T.cluster (f u) = T.cluster (f v)) : T.reaches (f u) (f v) := by
            rcases visible_comparable z.right.valid (visible z.right _) ee.ge with h | h
            · exact h
            have := same_cluster_ordinary z.right h (f.injective.ne (Ne.symm eq)) ee.symm
            have := mem_retics.mp (z.retic hu).1
            omega
          exact iff_of_true (dir a ec) (dir b ed)
        have ht := (ends_iff s.valid).mpr ⟨hu,hs⟩
        exact iff_of_false (fun h => eq (e.injective (reaches_antisymm a.right.valid h
          ((a.anchor ht).1 _ ec.symm)))) (fun h => eq (g.injective
            (reaches_antisymm b.right.valid h ((b.anchor ht).1 _ ed.symm))))
      · have hs : u ∈ G.senders := by
          by_contra hn
          rw [(s.zero u).mpr hn] at hx
          omega
        let w : ↥G.senders := ⟨u,hs⟩
        have hl : s.rank (q w).val < s.rank u := (he w).2.1
        have rev : H.reaches (e v) (e u) ↔ K.reaches (g v) (g u) := by
          rw [shorter a he w hx ec.symm,shorter b hg w hx ed.symm]
          exact and_congr_right fun _ => ih _ (by omega : s.rank v + s.rank (q w).val < m)
            v (q w).val le_rfl
        exact ⟨fun hu => (visible_comparable b.right.valid (visible b.right _) ed.ge).resolve_right
          (fun hv => eq (e.injective (reaches_antisymm a.right.valid hu (rev.mpr hv)))),
          fun hu => (visible_comparable a.right.valid (visible a.right _) ec.ge).resolve_right
          (fun hv => eq (g.injective (reaches_antisymm b.right.valid hu (rev.mp hv))))⟩
    · have en : K.cluster (g u) ≠ K.cluster (g v) := by rw [← hc,← hc];exact ec
      constructor
      · intro hr
        apply reaches_cluster b.right
        rw [← hc,← hc]
        exact Finset.ssubset_iff_subset_ne.mpr ⟨reaches_cluster_subset hr,Ne.symm ec⟩
      · intro hr
        apply reaches_cluster a.right
        rw [hc,hc]
        exact Finset.ssubset_iff_subset_ne.mpr ⟨reaches_cluster_subset hr,Ne.symm en⟩

theorem records_edges (a : Skeleton G H e) (b : Skeleton G K g)
    (he : s.Records e q) (hg : s.Records g q) (x y : G.Vertex)
    (ha : H.arc (e x) (e y) = true) : K.arc (g x) (g y) = true := by
  by_cases hc : H.cover (e x) (e y)
  · have ht := records_order a b he hg
    refine cover.arc ⟨(ht _ _).mp hc.1,g.injective.ne (fun h => hc.2.1 (congrArg e h)),?_⟩
      b.right.valid
    intro z hz hz'
    obtain ⟨v,rfl⟩ := g.surjective z
    exact (hc.2.2 _ ((ht x v).mpr hz) ((ht v y).mpr hz')).imp
      (fun eq => congrArg g (e.injective eq)) (fun eq => congrArg g (e.injective eq))
  · have hd := a.symm.short (show H.bypass (e x) (e y) from ⟨ha,hc⟩)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hd
    exact (b.short hd).1

theorem records_iso (a : Skeleton G H e) (b : Skeleton G K g)
    (he : s.Records e q) (hg : s.Records g q) : ArcIso H K := by
  refine ⟨e.symm.trans g,?_,fun i => by simp [← a.leaf,b.leaf],?_⟩
  · apply reaches_antisymm b.right.valid _ (b.right.1 _)
    obtain ⟨u,hu⟩ := g.surjective K.root
    have hh := (records_order a b he hg (e.symm H.root) u).mp
      (by rw [Equiv.apply_symm_apply];exact a.right.1 _)
    exact hu ▸ hh
  · intro x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact Bool.eq_iff_iff.mpr ⟨records_edges a b he hg u v,records_edges b a hg he u v⟩
end Schedule

end TripartitionFibresChallenge
