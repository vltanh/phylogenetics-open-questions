module

public import TripletMax.Sparse

@[expose] public section

namespace TripletMax

open Finset
variable {w f : Price} {H V : Finset Clade} {A B C X : Clade}

theorem complement_proper {B A : Clade} (b : B.Nonempty) (sub : B ⊂ A) :
    (A \ B).Nonempty ∧ A \ B ⊂ A := by
  obtain ⟨x,hx⟩ := b
  exact ⟨sdiff_nonempty.mpr sub.2,
    ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (sub.1 hx))).2 hx⟩⟩

/-- `lem:table` Every represented value is attained by a tree. -/
theorem table_realized (p : Priced w H) (tab : ExactTable w X H V f)
    (A : Clade) (key : A ∈ V) (ha : A.Nonempty) (sub : A ⊆ X) :
    ∃ t, On A t ∧ price w t = f A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have pick := (tab A key ha sub).1
    rcases (offer_iff p _).mp pick with ⟨one,score⟩|⟨B,hb,⟨b,ba,path⟩,score⟩|
      ⟨B,hb,⟨b,ba,hc⟩,score⟩
    · obtain ⟨x, rfl⟩ := card_eq_one.mp one
      exact ⟨_, singleton_on x, score.symm⟩
    · obtain ⟨t,ht,q⟩ := ih B ba hb b (ba.1.trans sub)
      obtain ⟨s,hs,a⟩ := paid_extension ba path t ht
      exact ⟨s,hs, by rw [a, q, score]⟩
    · obtain ⟨c,ca⟩ := complement_proper b ba
      obtain ⟨l,hl,u⟩ := ih B ba hb b (ba.1.trans sub)
      obtain ⟨r,hr,v⟩ := ih _ ca hc c (ca.1.trans sub)
      have id : B ∪ (A \ B) = A := by rw [union_comm, sdiff_union_of_subset ba.1]
      exact ⟨_, id ▸ fork_on hl hr disjoint_sdiff,
        by rw [price, u, v, hl.2, hr.2, id, score]⟩

theorem Anchor.at_key {t : Tree} (h : Anchor w V f t) (key : leaves t ∈ V) :
    f (leaves t) ≤ price w t := by
  obtain ⟨B,_,_,_,_,hf,hk⟩ := h
  rw [← hk key]
  exact hf

theorem root_anchor (t : Tree) (key : leaves t ∈ V)
    (bound : f (leaves t) ≤ price w t) : Anchor w V f t := by
  exact ⟨_,key,leaves_live _,Subset.rfl,by rw [safe_same]; exact Nat.one_pos,bound,
    fun _ => rfl⟩

theorem leaf_anchor (p : Priced w H) (tab : ExactTable w X H (states X H) f)
    (x : ℕ) (hx : x ∈ X) : Anchor w (states X H) f (.leaf x) := by
  have key := state_tip H hx
  refine root_anchor _ key ?_
  exact (tab _ key (singleton_nonempty x) (singleton_subset_iff.mpr hx)).2 0
    ((offer_iff p _).mpr (.inl ⟨card_singleton _, rfl⟩))

theorem extend_anchor (p : Priced w H) (tab : ExactTable w X H (states X H) f)
    (t : Tree) (x : ℕ) (hx : x ∉ leaves t) (sub : insert x (leaves t) ⊆ X)
    (ha : Anchor w (states X H) f t) :
    Anchor w (states X H) f (.fork t (.leaf x)) := by
  obtain ⟨B,hb,nb,ba,path,cost,eq⟩ := ha
  have lt := Finset.ssubset_of_subset_of_ssubset ba (ssubset_insert hx)
  have add : 0 < safe w B (insert x (leaves t)) := by
    apply safe_extend ba x hx path
    by_cases z : w (leaves t) = 0
    · exact .inr z
    exact .inl (eq (state_weight X p z)).symm
  have same : leaves (.fork t (.leaf x)) = insert x (leaves t) := by simp [leaves]
  by_cases key : insert x (leaves t) ∈ states X H
  · refine root_anchor _ (same.symm ▸ key) ?_
    have k := (tab _ key (insert_nonempty ..) sub).2 (f B + w (insert x (leaves t)))
      ((offer_iff p _).mpr (.inr (.inl ⟨_,hb,⟨nb,lt,add⟩,rfl⟩)))
    rw [same]
    simpa [price,leaves] using k.trans (Nat.add_le_add_right cost _)
  · refine ⟨B,hb,nb,same.symm ▸ lt.1,same.symm ▸ add,?_, fun h =>
        False.elim (key (same ▸ h))⟩
    rw [price]
    omega

/-- `lem:rotation` Obstructed rotations give represented splits. -/
theorem split_states (X : Clade) (p : Priced w H)
    (separate : Disjoint B C) (away : Disjoint A (B ∪ C))
    (u : w (A ∪ B) ≠ 0) (v : w (A ∪ C) ≠ 0) :
    A ∪ (B ∪ C) ∈ states X H ∧ A ∈ states X H ∧ B ∪ C ∈ states X H := by
  have packed := state_pair X ((p _).mpr u) ((p _).mpr v)
  rw [← union_union_distrib_left, ← union_inter_distrib_left,
    Finset.disjoint_iff_inter_eq_empty.mp separate, union_empty,
    union_sdiff_cancel_left away] at packed
  exact packed

theorem split_anchor (p : Priced w H) (tab : ExactTable w X H V f)
    {l r : Tree} (hl : Anchor w V f l) (hr : Anchor w V f r)
    (hd : Disjoint (leaves l) (leaves r)) (sub : leaves (.fork l r) ⊆ X)
    (keys : leaves (.fork l r) ∈ V ∧ leaves l ∈ V ∧ leaves r ∈ V) :
    Anchor w V f (.fork l r) := by
  apply root_anchor _ keys.1
  apply le_trans _ (Nat.add_le_add_right
    (Nat.add_le_add (hl.at_key keys.2.1) (hr.at_key keys.2.2)) _)
  apply (tab _ keys.1 (leaves_live _) sub).2
  rw [offer_iff p]
  refine .inr (.inr ⟨_,keys.2.1,⟨leaves_live _,fresh_union hd (leaves_live _),?_⟩,?_⟩)
  · rw [leaves, union_sdiff_cancel_left hd]
    exact keys.2.2
  · rw [leaves, union_sdiff_cancel_left hd]

theorem rotation {l r s : Tree} (z : w (leaves l ∪ leaves r) = 0) :
    leaves (.fork (.fork l r) s) = leaves (.fork l (.fork r s)) ∧
    price w (.fork (.fork l r) s) ≤ price w (.fork l (.fork r s)) := by
  simp only [leaves, price, union_assoc, z, true_and]
  omega

theorem transfer_anchor {a b : Tree} (h : Anchor w V f a)
    (eq : leaves a = leaves b) (le : price w a ≤ price w b) :
    Anchor w V f b := by
  obtain ⟨B,k,n,i,y,q,r⟩ := h
  rw [eq] at i y r
  exact ⟨_,k,n,i,y,q.trans le,r⟩

/-- `lem:rotation` Every candidate admits a lower bound at a represented state. -/
theorem anchor_every (p : Priced w H) (tab : ExactTable w X H (states X H) f)
    (t : Tree) (ht : WellFormed t) (sub : leaves t ⊆ X) :
    Anchor w (states X H) f t := by
  suffices ∀ A : Clade, ∀ t, On A t → A ⊆ X → Anchor w (states X H) f t from
    this _ _ ⟨ht,rfl⟩ sub
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro u hu ax
    cases u with
    | leaf x =>
      apply leaf_anchor p tab
      exact ax (hu.2 ▸ (mem_singleton_self x : x ∈ leaves (.leaf x)))
    | fork l r =>
      induction r generalizing l with
      | leaf x =>
        obtain ⟨⟨hl,_,d⟩,eq⟩ := hu
        have s : leaves l ⊂ A := eq ▸ fresh_union d (leaves_live (.leaf x))
        apply extend_anchor p tab _ _ (by simpa [leaves] using d) _
          (ih _ s _ ⟨hl,rfl⟩ (s.1.trans ax))
        simpa [leaves] using (eq.symm ▸ ax : leaves (.fork l (.leaf x)) ⊆ X)
      | fork m r im ir =>
        obtain ⟨⟨hl,⟨hm,hr,b⟩,d⟩,eq⟩ := hu
        have hd : Disjoint (leaves l) (leaves m ∪ leaves r) := d
        obtain ⟨dm,dr⟩ := disjoint_union_right.mp hd
        have ln : leaves l ∪ (leaves m ∪ leaves r) = A := eq
        by_cases a : w (leaves l ∪ leaves m) = 0
        · obtain ⟨same,le⟩ := rotation (s := r) a
          apply transfer_anchor _ same le
          exact ir _ ⟨⟨⟨hl,hm,dm⟩,hr,disjoint_union_left.mpr ⟨dr,b⟩⟩,same.trans eq⟩
        by_cases c : w (leaves l ∪ leaves r) = 0
        · obtain ⟨same,le⟩ := rotation (s := m) c
          have swap : leaves (.fork l (.fork r m)) = leaves (.fork l (.fork m r)) := by
            simp only [leaves, union_comm (leaves r) (leaves m)]
          have cost : price w (.fork l (.fork r m)) = price w (.fork l (.fork m r)) := by
            simp only [price, leaves, union_comm (leaves r) (leaves m)]
            omega
          apply transfer_anchor _ (same.trans swap) (le.trans_eq cost)
          exact im _ ⟨⟨⟨hl,hr,dr⟩,hm,disjoint_union_left.mpr ⟨dm,b.symm⟩⟩,
            same.trans (swap.trans eq)⟩
        have lt : leaves l ⊂ A := by rw [← ln]; exact fresh_union hd (leaves_live (.fork m r))
        have rt : leaves (.fork m r) ⊂ A := by
          rw [← ln, union_comm (leaves l)]
          exact fresh_union d.symm (leaves_live l)
        exact split_anchor p tab (ih _ lt _ ⟨hl,rfl⟩ (lt.1.trans ax))
          (ih _ rt _ ⟨⟨hm,hr,b⟩,rfl⟩ (rt.1.trans ax))
          d (eq.symm ▸ ax) (split_states X p b hd a c)

/-- `thm:rf` Minimum internal price for a finitely supported nonnegative cost. -/
theorem sparse_minimum (p : Priced w H) (X : Clade) (h : X.Nonempty) :
    let F := costs w H (states X H) X.card
    (∃ t, On X t ∧ price w t = F X) ∧ ∀ t, On X t → F X ≤ price w t := by
  have tab := costs_exact p X
  refine ⟨table_realized p tab X (state_root _ _) h Subset.rfl, fun t ht => ?_⟩
  have d := anchor_every p tab t ht.1 ht.2.subset
  have k : leaves t ∈ states X H := ht.2.symm ▸ state_root X H
  have a := d.at_key k
  rw [ht.2] at a
  exact a

/-- `thm:rf` An optimal species tree attains the tabulated RF score. -/
theorem maxrf_exact (P : Family) (X : Clade) (h : X.Nonempty) (all : ∀ g ∈ P, On X g) :
    (∃ t, On X t ∧ sumRF t P = bestRF P X) ∧
    ∀ t, On X t → sumRF t P ≤ bestRF P X := by
  obtain ⟨⟨s,hs,v⟩, q⟩ := sparse_minimum (w := freq P) (support_iff P) X h
  constructor
  · have := full_rf_price X P s hs all
    exact ⟨s,hs,by unfold bestRF; omega⟩
  · intro t ht
    have := full_rf_price X P t ht all
    have := q _ ht
    unfold bestRF
    omega

/-- `thm:rf` Exact decision from the optimal RF score. -/
theorem maxrf_threshold (P : Family) (X : Clade) (h : X.Nonempty)
    (all : ∀ g ∈ P, On X g) (k : ℕ) :
    k ≤ bestRF P X ↔ ∃ t, On X t ∧ k ≤ sumRF t P := by
  obtain ⟨⟨t,ht,eq⟩,bd⟩ := maxrf_exact P X h all
  exact ⟨fun le => ⟨_,ht,le.trans_eq eq.symm⟩,
    fun ⟨_,y,v⟩ => v.trans (bd _ y)⟩

end TripletMax
