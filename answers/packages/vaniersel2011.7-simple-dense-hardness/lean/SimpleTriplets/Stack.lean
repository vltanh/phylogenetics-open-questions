module

public import SimpleTriplets.Substitute
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset

variable {a b c d : Tree} {x y z w : ℕ} {C X F : Taxa}

variable {s : Cost} {n k r h : ℕ}

theorem Tree.avoids (hd : z ∈ d.labels) (h : C ∈ (a.graft z d).clades) (hn : z ∉ C) :
    C ∈ d.clades ∨ C ∈ a.clades := by
  rcases graft_source hd h with e|⟨e,_⟩|⟨D,_,hz,rfl⟩
  · exact Or.inl e
  · exact Or.inr e
  exact (hn (mem_union_left _ hz)).elim

theorem Marked.stack (up : Marked a b z) (lo : Marked c d z) (e : a.labels ∩ c.labels = {z}) :
    Marked (a.graft z c) (b.graft z d) z := by
  have byz : z ∈ b.labels := up.eq ▸ up.tag
  have dz : z ∈ d.labels := lo.eq ▸ lo.tag
  have fresh : ∀ v ∈ a.labels, v ∈ c.labels → v = z := by
    intro v hv hvc
    exact mem_singleton.mp (e ▸ mem_inter.mpr ⟨hv,hvc⟩ : v ∈ ({z} : Taxa))
  have fresh' : ∀ v ∈ b.labels, v ∈ d.labels → v = z := by
    rw [← up.eq,← lo.eq]
    exact fresh
  refine ⟨⟨Tree.graft_valid up.left lo.left fresh lo.tag,
    Tree.graft_valid up.right lo.right fresh' dz,?_⟩,?_,?_⟩
  · rw [Tree.graft_labels up.tag lo.tag,Tree.graft_labels byz dz,up.eq,lo.eq]
  · rw [Tree.graft_labels up.tag lo.tag]
    exact mem_union_left _ up.tag
  intro C hc hn
  obtain ⟨hl,hr⟩ := mem_inter.mp hc
  rcases Tree.avoids lo.tag hl hn with l|l <;> rcases Tree.avoids dz hr hn with r|r
  · exact lo.through C (mem_inter.mpr ⟨l,r⟩) hn
  · exact card_le_one.mpr fun u hu v hv =>
      (fresh u (up.eq.symm ▸ Tree.clade_sub r hu) (Tree.clade_sub l hu)).trans
        (fresh v (up.eq.symm ▸ Tree.clade_sub r hv) (Tree.clade_sub l hv)).symm
  · exact card_le_one.mpr fun u hu v hv =>
      (fresh u (Tree.clade_sub l hu) (lo.eq.symm ▸ Tree.clade_sub r hu)).trans
        (fresh v (Tree.clade_sub l hv) (lo.eq.symm ▸ Tree.clade_sub r hv)).symm
  exact up.through C (mem_inter.mpr ⟨l,r⟩) hn

private def Build (s : Cost) (n h : ℕ) :=
  ∀ (z : ℕ) (F : Taxa), ∃ c d, Marked c d z ∧ c.labels.card = n + 1 ∧
    Disjoint (c.labels.erase z) F ∧ ordered s c d = h

private theorem append_build (law : CostLaws s) (u : Build s n h) (v : Build s k r) :
    Build s (n+k) (h+r) := by
  intro z F
  obtain ⟨a,b,up,na,da,ha⟩ := u z F
  obtain ⟨c,d,lo,nc,dc,hc⟩ := v z (a.labels ∪ F)
  rw [disjoint_union_right] at dc
  have e : a.labels ∩ c.labels = {z} := by
    ext w
    simp only [mem_inter,mem_singleton]
    constructor
    · rintro ⟨l,r⟩
      exact Classical.byContradiction fun hn => disjoint_left.mp dc.1 (mem_erase.mpr ⟨hn,r⟩) l
    rintro rfl
    exact ⟨up.tag,lo.tag⟩
  refine ⟨_,_,up.stack lo e,?_,?_,?_⟩
  · rw [Tree.graft_labels up.tag lo.tag]
    have size := card_union_add_card_inter a.labels c.labels
    rw [e,card_singleton] at size
    omega
  · rw [Tree.graft_labels up.tag lo.tag,erase_union_distrib,disjoint_union_left]
    exact ⟨da,dc.2⟩
  rw [law.graft up.toPair lo.toPair up.tag lo.tag e,ha,hc]

private theorem build_any {a b : Tree} (law : CostLaws s) (p : Pair a b) (hn : 2 ≤ a.labels.card) :
    Build s (a.labels.card - 1) (ordered s a b) := by
  by_cases prime : NoSharedCluster a b
  · intro z F
    obtain ⟨c,d,good,pr,eq,tz,df,cost⟩ := law.rename p prime z F
    refine ⟨c,d,⟨good,tz,?_⟩,by omega,df,cost⟩
    intro C mem miss
    exact (pr C mem).resolve_right (fun e => miss (e.symm ▸ tz))
  unfold NoSharedCluster at prime
  push Not at prime
  obtain ⟨C,hC,hbig,hprop⟩ := prime
  have sub : C ⊂ a.labels := Finset.ssubset_iff_subset_ne.mpr
    ⟨Tree.clade_sub (mem_inter.mp hC).1,hprop⟩
  have hlt := card_lt_card sub
  obtain ⟨u,v,g,f,pu,pg,cu,cg,eq⟩ := law.split p C hC hbig sub
  have hu := build_any law pu (by omega)
  have hg := build_any law pg (by omega)
  have dec : a.labels.card - 1 = (u.labels.card - 1) + (g.labels.card - 1) := by omega
  rw [eq,dec]
  exact append_build law hu hg
termination_by a.labels.card
decreasing_by all_goals omega

private theorem copies (law : CostLaws s) (u : Build s n h) (m : ℕ) (hm : 1 ≤ m) :
    Build s (m*n) (m*h) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · simp [hz,u]
    rw [Nat.succ_mul,Nat.succ_mul]
    exact append_build law (ih (by omega)) u

theorem stacked (law : CostLaws s) (p : Pair a b) (hn : 2 ≤ a.labels.card)
    (m : ℕ) (hm : 1 ≤ m) (z : ℕ) (F : Taxa) :
    ∃ c d, Marked c d z ∧ c.labels.card = m * (a.labels.card - 1) + 1 ∧
      Disjoint (c.labels.erase z) F ∧ ordered s c d = m * ordered s a b :=
  copies law (build_any law p hn) m hm z F

end SimpleTriplets
