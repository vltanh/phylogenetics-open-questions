module

public import MdcKernel.Graft

@[expose] public section

namespace MdcKernel
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Cluster weight table underlying exact subset dynamic programming. -/
def weight (g : ι → Tree α) (a : Finset α) : ℕ := ∑ i, extra (g i) a

def treeWeight (w : Finset α → ℕ) (s : Tree α) : ℕ := ∑ a ∈ clades s, w a

 theorem total_eq_treeWeight (g : ι → Tree α) (s : Tree α) :
    total g s = treeWeight (weight g) s := by
  unfold total dc treeWeight weight
  exact Finset.sum_comm

 theorem treeWeight_node (w : Finset α → ℕ) (l r : Tree α)
    (hd : Disjoint (leaves l) (leaves r)) :
    treeWeight w (.node l r) =
      w (leaves l ∪ leaves r) + treeWeight w l + treeWeight w r := by
  unfold treeWeight
  rw [clades, Finset.sum_insert (root_not_child_clades hd),
    Finset.sum_union (disjoint_clades hd)]
  omega

/-- A lower certificate for every tree on a subset of `u`. The displayed
inequalities are exactly the singleton and split checks in a subset DP. -/
def Bellman (u : Finset α) (w p : Finset α → ℕ) : Prop :=
  (∀ x ∈ u, p {x} ≤ w {x}) ∧
  ∀ a b : Finset α, a.Nonempty → b.Nonempty → Disjoint a b →
    a ∪ b ⊆ u → p (a ∪ b) ≤ w (a ∪ b) + p a + p b

 theorem bellman_lower_bound (u : Finset α) (w p : Finset α → ℕ)
    (hp : Bellman u w p) (s : Tree α) (hs : Valid s) (hu : leaves s ⊆ u) :
    p (leaves s) ≤ treeWeight w s := by
  induction s with
  | leaf x =>
      have hx : x ∈ u := hu (by simp [leaves])
      simpa [leaves, treeWeight, clades] using hp.1 x hx
  | node l r ihl ihr =>
      obtain ⟨hl, hr, hd⟩ := hs
      have hlu : leaves l ⊆ u := Finset.subset_union_left.trans hu
      have hru : leaves r ⊆ u := Finset.subset_union_right.trans hu
      have hleft := ihl hl hlu
      have hright := ihr hr hru
      have hsplit := hp.2 (leaves l) (leaves r) (leaves_nonempty l)
        (leaves_nonempty r) hd hu
      rw [treeWeight_node w l r hd]
      exact hsplit.trans (by omega)

/-- A potential table and a literal tree attaining its root value certify an
exact local MDC optimum, not merely the consistency of an abstract score table. -/
 theorem bellman_mdc_certificate (u : Finset α) (g : ι → Tree α)
    (p : Finset α → ℕ) (hp : Bellman u (weight g) p)
    (s : Tree α) (_hs : Valid s) (_hleaves : leaves s = u)
    (hattain : total g s = p u) :
    ∀ t, Valid t → leaves t = u → total g s ≤ total g t := by
  intro t ht htu
  have hbound := bellman_lower_bound u (weight g) p hp t ht
    (htu ▸ Finset.Subset.refl u)
  rw [htu, ← total_eq_treeWeight g t] at hbound
  rw [hattain]
  exact hbound

/-- The number of ordered disjoint assignments of elements of a d-set to
left child, right child, or neither is exactly 3^d. -/
 theorem split_assignment_count (d : ℕ) :
    Fintype.card (Fin d → Fin 3) = 3 ^ d := by simp

end MdcKernel

namespace MdcKernel

/-- Three literal labelled triplets, used only to document the published
minimum-rooted-triplet-inconsistency boundary for incomplete inputs. -/
def triplet0 : Tree (Fin 3) := .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)
def triplet1 : Tree (Fin 3) := .node (.node (.leaf 0) (.leaf 2)) (.leaf 1)
def triplet2 : Tree (Fin 3) := .node (.node (.leaf 1) (.leaf 2)) (.leaf 0)

 theorem triplet_dc_table :
    (dc triplet0 triplet0, dc triplet0 triplet1, dc triplet0 triplet2) =
      (0, 1, 1) := by decide

end MdcKernel


namespace MdcKernel

variable {α : Type*} [DecidableEq α]

/-- Restriction with unary vertices suppressed. Only nonempty restrictions are scored. -/
def restrictTo (u : Finset α) : Tree α → Tree α
  | .leaf x => .leaf x
  | .node l r =>
      if leaves l ∩ u = ∅ then restrictTo u r
      else if leaves r ∩ u = ∅ then restrictTo u l
      else .node (restrictTo u l) (restrictTo u r)

 theorem restriction_spec (u : Finset α) (s : Tree α) (hs : Valid s)
    (hn : leaves s ∩ u ≠ ∅) :
    Valid (restrictTo u s) ∧ leaves (restrictTo u s) = leaves s ∩ u ∧
    ∀ a ∈ clades s, a ∩ u ≠ ∅ → a ∩ u ∈ clades (restrictTo u s) := by
  induction s with
  | leaf x =>
    have hx : x ∈ u := by
      obtain ⟨z,hz⟩ := Finset.ne_empty_iff_nonempty.mp hn
      simpa [Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1] using (Finset.mem_inter.mp hz).2
    simp [restrictTo, Valid, leaves, clades, hx]
  | node l r il ir =>
    obtain ⟨vl, vr, hd⟩ := hs
    rw [leaves, Finset.union_inter_distrib_right] at hn ⊢
    rw [restrictTo]
    have vanish : ∀ t : Tree α, leaves t ∩ u = ∅ → ∀ a ∈ clades t, a ∩ u = ∅ := by
      intro t h a ha
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxa,hxu⟩ := Finset.mem_inter.mp hx
      have he : x ∈ leaves t ∩ u := Finset.mem_inter.mpr ⟨clade_subset t ha hxa,hxu⟩
      simp [h] at he
    by_cases hl : leaves l ∩ u = ∅
    · rw [ite_eq_left hl, hl, Finset.empty_union]
      have hr : leaves r ∩ u ≠ ∅ := by simpa [hl] using hn
      obtain ⟨v,h,sub⟩ := ir vr hr
      refine ⟨v,h,?_⟩
      intro a ha ne
      simp only [clades, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with rfl|ha|ha
      · rw [Finset.union_inter_distrib_right,hl,Finset.empty_union,← h]
        exact root_mem_clades _
      · exact (ne (vanish l hl a ha)).elim
      · exact sub a ha ne
    rw [ite_eq_right hl]
    obtain ⟨v,h,sub⟩ := il vl hl
    by_cases hr : leaves r ∩ u = ∅
    · rw [ite_eq_left hr, hr, Finset.union_empty]
      refine ⟨v,h,?_⟩
      intro a ha ne
      simp only [clades, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with rfl|ha|ha
      · rw [Finset.union_inter_distrib_right,hr,Finset.union_empty,← h]
        exact root_mem_clades _
      · exact sub a ha ne
      · exact (ne (vanish r hr a ha)).elim
    rw [ite_eq_right hr]
    obtain ⟨w,g,sub'⟩ := ir vr hr
    have hd' : Disjoint (leaves (restrictTo u l)) (leaves (restrictTo u r)) := by
      rw [h,g]
      exact hd.mono Finset.inter_subset_left Finset.inter_subset_left
    refine ⟨⟨v,w,hd'⟩,by rw [leaves,h,g],?_⟩
    intro a ha ne
    simp only [clades, Finset.mem_insert, Finset.mem_union] at ha ⊢
    rcases ha with rfl|ha|ha
    · exact Or.inl (by rw [Finset.union_inter_distrib_right,h,g])
    · exact Or.inr (Or.inl (sub a ha ne))
    · exact Or.inr (Or.inr (sub' a ha ne))

 theorem clade_laminar (s : Tree α) (hs : Valid s) {a b : Finset α}
    (ha : a ∈ clades s) (hb : b ∈ clades s) : a ⊆ b ∨ b ⊆ a ∨ Disjoint a b := by
  induction s with
  | leaf x =>
    simp only [clades,Finset.mem_singleton] at ha hb
    exact Or.inl (by rw [ha,hb])
  | node l r il ir =>
    obtain ⟨vl,vr,hd⟩ := hs
    have sa := clade_subset (.node l r) ha
    have sb := clade_subset (.node l r) hb
    simp only [clades, Finset.mem_insert, Finset.mem_union] at ha hb
    rcases ha with rfl|ha|ha
    · exact Or.inr (Or.inl sb)
    · rcases hb with rfl|hb|hb
      · exact Or.inl sa
      · exact il vl ha hb
      · exact Or.inr (Or.inr (hd.mono (clade_subset l ha) (clade_subset r hb)))
    · rcases hb with rfl|hb|hb
      · exact Or.inl sa
      · exact Or.inr (Or.inr (hd.symm.mono (clade_subset r ha) (clade_subset l hb)))
      · exact ir vr ha hb

def mixedBelow (g : Tree α) (a v : Finset α) : Finset (Finset α) :=
  (clades g).filter fun b => b ⊂ v ∧ ¬ Disjoint a b ∧ ¬ b ⊆ a

 theorem mixed_budget (g t : Tree α) (hg : Valid g) (ht : Valid t)
    (he : leaves t = leaves g) (a : Finset α) (ha : a ∈ clades t) :
    ∃ v ∈ clades g, a ⊆ v ∧ (mixedBelow g a v).card ≤ dc g t := by
  let cand := (clades g).filter fun v => a ⊆ v
  have hn : cand.Nonempty :=
    ⟨leaves g, Finset.mem_filter.mpr ⟨root_mem_clades _, he ▸ clade_subset t ha⟩⟩
  obtain ⟨v,hv,hl⟩ := Finset.exists_min_image cand Finset.card hn
  obtain ⟨hv',hav⟩ := Finset.mem_filter.mp hv
  refine ⟨v,hv',hav,?_⟩
  have sub : mixedBelow g a v ⊆ clades g \ clades t := by
    intro b hb
    obtain ⟨hbg,hbv,nd,ns⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_sdiff.mpr ⟨hbg,?_⟩
    intro hbt
    rcases clade_laminar t ht ha hbt with h|h|h
    · exact (Finset.card_lt_card hbv).not_ge (hl b (Finset.mem_filter.mpr ⟨hbg,h⟩))
    · exact ns h
    · exact nd h
  have eq : (clades g).card = (clades t).card := by
    have cg := clades_card g hg
    have ct := clades_card t ht
    rw [he] at ct
    omega
  have rev : (clades g \ clades t).card = (clades t \ clades g).card := by
    rw [← Finset.card_sdiff_add_card_inter (clades g) (clades t),
      ← Finset.card_sdiff_add_card_inter (clades t) (clades g),Finset.inter_comm] at eq
    omega
  exact (Finset.card_le_card sub).trans (rev ▸ missing_clades_le_dc g t he)

 theorem anchor_frontier (g s : Tree α) (hg : Valid g) (hs : Valid s)
    (hc : leaves g ⊆ leaves s) (a : Finset α) (ha : a ∈ clades s)
    (hn : a ∩ leaves g ≠ ∅) :
    ∃ v ∈ clades g, a ∩ leaves g ⊆ v ∧
      (mixedBelow g (a ∩ leaves g) v).card ≤ dc g (restrictTo (leaves g) s) := by
  have he := Finset.inter_eq_right.mpr hc
  have ne : leaves s ∩ leaves g ≠ ∅ := by rw [he]; exact (leaves_nonempty g).ne_empty
  obtain ⟨v,e,h⟩ := restriction_spec (leaves g) s hs ne
  exact mixed_budget g _ hg v (e.trans he) _ (h a ha hn)

 theorem anchor_average {ι : Type*} (f : ι → ℕ) (w : Finset ι)
    (hn : w.Nonempty) (k : ℕ) (h : ∑ i ∈ w, f i ≤ k) :
    ∃ i ∈ w, f i ≤ k / w.card := by
  obtain ⟨i,hi,hle⟩ := Finset.exists_min_image w f hn
  refine ⟨i,hi,(Nat.le_div_iff_mul_le (Finset.card_pos.mpr hn)).mpr ?_⟩
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum hle).trans h


def inducedCost (g t : Tree α) : ℕ :=
  if leaves t ∩ leaves g = ∅ then 0 else dc g (restrictTo (leaves g) t)

 theorem induced_join (g l r : Tree α) (hs : Valid (.node l r)) :
    inducedCost g (.node l r) = inducedCost g l + inducedCost g r +
      if leaves l ∩ leaves g = ∅ ∨ leaves r ∩ leaves g = ∅ then 0
      else extra g ((leaves l ∪ leaves r) ∩ leaves g) := by
  obtain ⟨vl,vr,hd⟩ := hs
  unfold inducedCost
  rw [leaves,Finset.union_inter_distrib_right,restrictTo]
  by_cases hl : leaves l ∩ leaves g = ∅
  · simp [hl]
  by_cases hr : leaves r ∩ leaves g = ∅
  · simp [hr,hl]
  have hn : leaves l ∩ leaves g ∪ leaves r ∩ leaves g ≠ ∅ := by
    intro he
    exact hl (Finset.union_eq_empty.mp he).1
  obtain ⟨_,el,_⟩ := restriction_spec _ l vl hl
  obtain ⟨_,er,_⟩ := restriction_spec _ r vr hr
  have hdis : Disjoint (leaves (restrictTo (leaves g) l)) (leaves (restrictTo (leaves g) r)) := by
    rw [el,er]
    exact hd.mono Finset.inter_subset_left Finset.inter_subset_left
  simp only [hn,hl,hr,or_self,ite_false]
  rw [dc_species_node _ _ _ hdis,el,er]
  omega

end MdcKernel
