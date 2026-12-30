module

public import LocusQuartets.SpeciesTree

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open LocusQuartets.Geometry

variable {α : Type*} [DecidableEq α] {A B : Set α}

namespace Tree

variable {l r t : Tree α} {e f : Population}

def Branch (t : Tree α) (A : Set α) : Prop :=
  ∃ b ∈ t.branches, A = (b.1 : Set α)

def Clade (t : Tree α) (A : Set α) : Prop := A = (t.tips : Set α) ∨ t.Branch A

theorem branch_fork : (fork l e r f).Branch A ↔ l.Clade A ∨ r.Clade A := by
  simp only [Branch, Clade, branches, List.mem_cons, List.mem_append]
  constructor
  · rintro ⟨b, rfl | rfl | hb | hb, rfl⟩
    · exact .inl (.inl rfl)
    · exact .inr (.inl rfl)
    · exact .inl (.inr ⟨b,hb,rfl⟩)
    · exact .inr (.inr ⟨b,hb,rfl⟩)
  · rintro ((h | ⟨b,hb,h⟩) | (h | ⟨b,hb,h⟩))
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨b,.inr (.inr (.inl hb)),h⟩
    · exact ⟨_,.inr (.inl rfl),h⟩
    · exact ⟨b,.inr (.inr (.inr hb)),h⟩

theorem Clade.subset (h : t.Clade A) : A ⊆ (t.tips : Set α) := by
  induction t with
  | leaf =>
    rcases h with rfl | h
    · exact Set.Subset.rfl
    · simp [Branch,branches] at h
  | fork l e r f ih jh =>
    rcases h with rfl | h
    · exact Set.Subset.rfl
    rw [tips, Finset.coe_union]
    exact branch_fork.mp h |>.elim (fun a => (ih a).trans Set.subset_union_left)
      (fun b => (jh b).trans Set.subset_union_right)

theorem Clade.nonempty (h : t.Clade A) : A.Nonempty := by
  induction t with
  | leaf x =>
    rcases h with rfl | h
    · exact (leaf x).tips_nonempty
    · simp [Branch,branches] at h
  | fork l e r f ih jh =>
    rcases h with rfl | h
    · exact (fork l e r f).tips_nonempty
    exact (branch_fork.mp h).elim ih jh

theorem Branch.proper (h : t.Branch A) (hv : t.Valid) : A.Nonempty ∧ Aᶜ.Nonempty := by
  refine ⟨Clade.nonempty (t := t) (.inr h), ?_⟩
  cases t with
  | leaf => simp [Branch,branches] at h
  | fork l e r f =>
    obtain ⟨_,_,hd⟩ := hv
    rcases branch_fork.mp h with a | b
    · obtain ⟨y,hy⟩ := r.tips_nonempty
      exact ⟨y, fun hn => Finset.disjoint_left.mp hd (a.subset hn) hy⟩
    · obtain ⟨x,hx⟩ := l.tips_nonempty
      exact ⟨x, fun hn => Finset.disjoint_left.mp hd hx (b.subset hn)⟩

theorem clades_compatible (hv : t.Valid) (ha : t.Clade A) (hb : t.Clade B) :
    Compatible A B := by
  induction t with
  | leaf =>
    rcases ha with rfl | ha
    · exact (Compatible.of_subset hb.subset).symm
    · simp [Branch,branches] at ha
  | fork l e r f ih jh =>
    obtain ⟨hl,hr,hd⟩ := hv
    rcases ha with rfl | ha
    · exact (Compatible.of_subset hb.subset).symm
    rcases hb with rfl | hb
    · exact Compatible.of_subset (Clade.subset (.inr ha))
    have hd' := Finset.disjoint_coe.mpr hd
    rcases branch_fork.mp ha with a | a <;> rcases branch_fork.mp hb with b | b
    · exact ih hl a b
    · exact Compatible.of_disjoint (hd'.mono a.subset b.subset)
    · exact Compatible.of_disjoint (hd'.symm.mono a.subset b.subset)
    · exact jh hr a b

theorem branches_compatible (hv : t.Valid) (ha : t.Branch A) (hb : t.Branch B) :
    Compatible A B := clades_compatible hv (.inr ha) (.inr hb)

omit [DecidableEq α] in
private theorem meets_both {L R : Set α} (hs : A ⊆ L ∪ R) (u : ¬ A ⊆ L) (v : ¬ A ⊆ R) :
    ∃ x y, x ∈ A ∧ x ∈ L ∧ x ∉ R ∧ y ∈ A ∧ y ∈ R ∧ y ∉ L := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp v
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp u
  exact ⟨x,y,hx,(hs hx).resolve_right hx',hx',hy,(hs hy).resolve_left hy',hy'⟩

/-- A compatible subset of a proper subtree is the full set of descendants
of one of its vertices. An outside taxon fixes the orientation. -/
private theorem clade_of_compatible (ha : A.Nonempty) (hs : A ⊆ (t.tips : Set α))
    (ho : (t.tips : Set α)ᶜ.Nonempty)
    (hc : ∀ {B}, t.Branch B → Compatible A B) : t.Clade A := by
  induction t with
  | leaf x =>
    left
    rw [tips,Finset.coe_singleton] at hs ⊢
    exact (Set.subset_singleton_iff_eq.mp hs).resolve_left ha.ne_empty
  | fork l e r f ih jh =>
    rw [tips, Finset.coe_union] at hs ho
    by_cases a : A ⊆ (l.tips : Set α)
    · right
      apply branch_fork.mpr
      exact .inl (ih a (ho.mono (Set.compl_subset_compl.mpr Set.subset_union_left))
        (fun h => hc (branch_fork.mpr (.inl (.inr h)))))
    by_cases b : A ⊆ (r.tips : Set α)
    · right
      apply branch_fork.mpr
      exact .inr (jh b (ho.mono (Set.compl_subset_compl.mpr Set.subset_union_right))
        (fun h => hc (branch_fork.mpr (.inr (.inr h)))))
    obtain ⟨x,y,hx,hxl,hxr,hy,hyr,hyl⟩ := meets_both hs a b
    obtain ⟨z,hz⟩ := ho
    have hz' : z ∉ A := fun h => hz (hs h)
    left
    rw [tips, Finset.coe_union]
    apply Set.Subset.antisymm hs
    intro u hu
    by_contra hn
    rcases hu with h | h
    · have hL := hc (B := (l.tips : Set α)) (branch_fork.mpr (.inl (.inl rfl)))
      exact hL hx hy hn hz' hxl hyl h (fun q => hz (.inl q))
    · have hR := hc (B := (r.tips : Set α)) (branch_fork.mpr (.inr (.inl rfl)))
      exact hR hy hx hn hz' hyr hxr h (fun q => hz (.inr q))

theorem maximal (hv : t.Valid) (ht : ∀ a, a ∈ t.tips)
    (ha : A.Nonempty) (hb : Aᶜ.Nonempty)
    (hc : ∀ {B}, t.Branch B → Compatible A B) : t.Branch A ∨ t.Branch Aᶜ := by
  cases t with
  | leaf x =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    have hab : a = b := (Finset.mem_singleton.mp (ht a)).trans (Finset.mem_singleton.mp (ht b)).symm
    exact (hb (hab ▸ ha)).elim
  | fork l e r f =>
    have L : (fork l e r f).Branch (l.tips : Set α) := branch_fork.mpr (.inl (.inl rfl))
    have R : (fork l e r f).Branch (r.tips : Set α) := branch_fork.mpr (.inr (.inl rfl))
    have hL := (L.proper hv).2
    have hR := (R.proper hv).2
    have hsub : ∀ U : Set α, U ⊆ (l.tips : Set α) ∪ (r.tips : Set α) :=
      fun _ x _ => Finset.mem_union.mp (ht x)
    rw [branch_fork, branch_fork]
    by_cases a : A ⊆ (l.tips : Set α)
    · exact .inl (.inl (clade_of_compatible ha a hL
        (fun h => hc (branch_fork.mpr (.inl (.inr h))))))
    by_cases b : A ⊆ (r.tips : Set α)
    · exact .inl (.inr (clade_of_compatible ha b hR
        (fun h => hc (branch_fork.mpr (.inr (.inr h))))))
    by_cases c : Aᶜ ⊆ (l.tips : Set α)
    · exact .inr (.inl (clade_of_compatible hb c hL
        (fun h => (hc (branch_fork.mpr (.inl (.inr h)))).compl_left)))
    by_cases d : Aᶜ ⊆ (r.tips : Set α)
    · exact .inr (.inr (clade_of_compatible hb d hR
        (fun h => (hc (branch_fork.mpr (.inr (.inr h)))).compl_left)))
    obtain ⟨x,y,hx,hxl,_,hy,_,hyl⟩ := meets_both (hsub _) a b
    obtain ⟨z,w,hz,hzl,_,hw,_,hwl⟩ := meets_both (hsub _) c d
    exact (hc L hx hy hz hw hxl hyl hzl hwl).elim

end Tree

/-- Forgetting the root gives the maximal system of compatible unrooted
splits. Complementary branches incident to the root give the same split. -/
def Full.topology (B : Full α) : Topology α where
  side := {U | B.tree.Branch U ∨ B.tree.Branch Uᶜ}
  proper := by
    rintro U (h|h)
    · exact h.proper B.valid
    · simpa using (h.proper B.valid).symm
  compatible := by
    rintro U V (u|u) (v|v)
    · exact Tree.branches_compatible B.valid u v
    · simpa using (Tree.branches_compatible B.valid v u).compl_left.symm
    · simpa using (Tree.branches_compatible B.valid u v).compl_left
    · simpa using (Tree.branches_compatible B.valid u v).compl_left.symm.compl_left.symm
  maximal := fun _ ha hb hc => Tree.maximal B.valid B.covers ha hb (fun h => hc _ (.inl h))

theorem Full.edge_iff (B : Full α) (U : Set α) :
    B.topology.Edge U ↔ B.tree.Branch U ∨ B.tree.Branch Uᶜ := Iff.rfl

end LocusQuartets.Species
