module
public import TerminalCompression.Defs
@[expose] public noncomputable section

namespace TerminalCompression

private theorem mem_ins {A : Finset (ℕ × ℕ)} {u v : ℕ} : u ∈ ins A v ↔ (u,v) ∈ A := by
  unfold ins
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨h, rfl⟩, rfl⟩
    exact h
  · intro h
    exact ⟨u,v,⟨h,rfl⟩,rfl⟩

private theorem mem_outs {A : Finset (ℕ × ℕ)} {u v : ℕ} : v ∈ outs A u ↔ (u,v) ∈ A := by
  unfold outs
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨h, rfl⟩, rfl⟩
    exact h
  · intro h
    exact ⟨u,v,⟨h,rfl⟩,rfl⟩

private theorem eligible_spec {n : ℕ} {G : Net n} {u v : ℕ} (h : (u,v) ∈ eligible G) :
    (u,v) ∈ G.arcs ∧ (outs G.arcs u).card = 1 ∧ (ins G.arcs v).card = 1 :=
  Finset.mem_filter.mp h

private theorem unique_member {s : Finset ℕ} {u v : ℕ} (h : s.card = 1)
    (hu : u ∈ s) (hv : v ∈ s) : u = v := by
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h
  exact (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm

private def IsHead {n : ℕ} (G : Net n) (u v : ℕ) :=
  u ∈ G.verts ∧ ins (eligible G) u = ∅ ∧ reach (eligible G) u v

private theorem head_exists {n : ℕ} {G : Net n} (hg : rooted G) {v : ℕ} (hv : v ∈ G.verts) :
    ∃ u, IsHead G u v := by
  obtain ⟨rank, hrank⟩ := hg.2.2.2.2.1
  generalize ht : rank v = k
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases he : ins (eligible G) v = ∅
    · exact ⟨v,hv,he,.refl⟩
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have edge := mem_ins.mp hw
      have original := (eligible_spec edge).1
      have hwv := (hg.2.2.2.1 _ original).1
      have decrease := hrank _ original
      rw [ht] at decrease
      obtain ⟨u, hh, empty, path⟩ := ih _ decrease hwv rfl
      exact ⟨u,hh,empty,path.tail edge⟩

private theorem head_unique {n : ℕ} {G : Net n} {u w v : ℕ}
    (hu : IsHead G u v) (hw : IsHead G w v) : u = w := by
  rcases hu with ⟨_, hnone, path⟩
  rcases hw with ⟨_, wnone, other⟩
  induction path with
  | refl =>
    cases other with
    | refl => rfl
    | tail _ edge =>
      have := mem_ins.mpr edge
      rw [hnone] at this
      exact (Finset.notMem_empty _ this).elim
  | @tail a b p edge ih =>
    cases other with
    | refl =>
      have := mem_ins.mpr edge
      rw [wnone] at this
      exact (Finset.notMem_empty _ this).elim
    | @tail a' _ p' edge' =>
      have eq := unique_member (eligible_spec edge).2.2
        (mem_ins.mpr (eligible_spec edge).1) (mem_ins.mpr (eligible_spec edge').1)
      cases eq
      exact ih p'

private theorem head_spec {n : ℕ} {G : Net n} (hg : rooted G) {v : ℕ} (hv : v ∈ G.verts) :
    IsHead G (headOf G v) v := by
  have h := head_exists hg hv
  change ∃ u ∈ G.verts, ins (eligible G) u = ∅ ∧ reach (eligible G) u v at h
  unfold headOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Both endpoints of an eligible arc have the same compression representative. -/
theorem eligible_heads_eq {n : ℕ} {G : Net n} (hg : rooted G) {u v : ℕ}
    (he : (u,v) ∈ eligible G) : headOf G u = headOf G v := by
  have uv := hg.2.2.2.1 _ (eligible_spec he).1
  have hu := head_spec hg uv.1
  exact head_unique ⟨hu.1,hu.2.1,hu.2.2.tail he⟩ (head_spec hg uv.2)

private theorem eligible_cluster {n : ℕ} {G : Net n} (hg : rooted G) {u v : ℕ}
    (he : (u,v) ∈ eligible G) : cluster G u = cluster G v := by
  classical
  have spec := eligible_spec he
  ext i
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro p
    rcases p.cases_head with heq | ⟨_, hstep, prest⟩
    ·
      have leaf : u ∈ Finset.univ.image G.leaf := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩
      rw [hg.2.2.2.2.2.2] at leaf
      have empty := (Finset.mem_filter.mp leaf).2
      have present := mem_outs.mpr spec.1
      rw [empty] at present
      exact (Finset.notMem_empty _ present).elim
    ·
      have eq := unique_member spec.2.1 (mem_outs.mpr spec.1) (mem_outs.mpr hstep)
      rwa [eq]
  · intro p
    exact Relation.ReflTransGen.head spec.1 p

private theorem eligible_path_cluster {n : ℕ} {G : Net n} (hg : rooted G) {u v : ℕ}
    (path : reach (eligible G) u v) : cluster G u = cluster G v := by
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (eligible_cluster hg edge)

private theorem head_cluster {n : ℕ} {G : Net n} (hg : rooted G) {v : ℕ}
    (hv : v ∈ G.verts) : cluster G (headOf G v) = cluster G v :=
  eligible_path_cluster hg (head_spec hg hv).2.2

private theorem quotient_arc {n : ℕ} {G : Net n} {u v : ℕ}
    (h : (u,v) ∈ G.arcs) (hneq : headOf G u ≠ headOf G v) :
    (headOf G u,headOf G v) ∈ (comp G).arcs := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u,v), h, rfl⟩, hneq⟩

private theorem project_reach {n : ℕ} {G : Net n} {u v : ℕ} (p : reach G.arcs u v) :
    reach (comp G).arcs (headOf G u) (headOf G v) := by
  induction p with
  | refl => exact .refl
  | @tail a b _ edge ih =>
    by_cases eq : headOf G a = headOf G b
    · rwa [← eq]
    · exact ih.tail (quotient_arc edge eq)

private theorem cluster_antitone {n : ℕ} {G : Net n} {u v : ℕ} (h : reach G.arcs u v) :
    cluster G v ⊆ cluster G u := by
  classical
  intro i hi
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h.trans hi

private theorem quotient_cluster_antitone {n : ℕ} {G : Net n} (hg : rooted G) {u v : ℕ}
    (h : reach (comp G).arcs u v) : cluster G v ⊆ cluster G u := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @tail x y _ edge ih =>
    obtain ⟨himage, _⟩ := Finset.mem_filter.mp edge
    obtain ⟨⟨a,b⟩, hab, heq⟩ := Finset.mem_image.mp himage
    have abv := hg.2.2.2.1 _ hab
    have substA : headOf G a = x := congrArg Prod.fst heq
    have substB : headOf G b = y := congrArg Prod.snd heq
    apply Finset.Subset.trans _ ih
    rw [← substA, ← substB, head_cluster hg abv.1, head_cluster hg abv.2]
    exact cluster_antitone (.single hab)

/-- Compression preserves the cluster at each vertex after replacing it by its path representative. -/
theorem cluster_at_representative {n : ℕ} {G : Net n} (hg : rooted G) {v : ℕ}
    (hv : v ∈ G.verts) : cluster (comp G) (headOf G v) = cluster G v := by
  classical
  ext i
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro p
    have leaf : G.leaf i ∈ G.verts := by
      have h : G.leaf i ∈ Finset.univ.image G.leaf := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      rw [hg.2.2.2.2.2.2] at h
      exact (Finset.mem_filter.mp h).1
    have member : i ∈ cluster G (G.leaf i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    have included := quotient_cluster_antitone hg p
    change cluster G (headOf G (G.leaf i)) ⊆ cluster G (headOf G v) at included
    rw [head_cluster hg leaf, head_cluster hg hv] at included
    simpa [cluster] using included member
  · exact project_reach

/-- Contracting all eligible chains leaves the hardwired cluster family unchanged. -/
theorem cluster_preservation {n : ℕ} {G : Net n} (hg : rooted G) :
    clusters (comp G) = clusters G := by
  classical
  ext C
  simp only [clusters, comp, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,(cluster_at_representative hg hv).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨headOf G v,⟨v,hv,rfl⟩,cluster_at_representative hg hv⟩


private theorem root_reaches_all {n : ℕ} {G : Net n} (hg : rooted G) {v : ℕ} (hv : v ∈ G.verts) :
    reach G.arcs G.root v := by
  obtain ⟨rank, hrank⟩ := hg.2.2.2.2.1
  generalize ht : rank v = k
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases he : ins G.arcs v = ∅
    · have singleton : v ∈ ({G.root} : Finset ℕ) :=
        hg.2.2.2.2.2.1 ▸ Finset.mem_filter.mpr ⟨hv,he⟩
      exact Finset.mem_singleton.mp singleton ▸ .refl
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have edge := mem_ins.mp hw
      have hwv := (hg.2.2.2.1 _ edge).1
      have decrease := hrank _ edge
      rw [ht] at decrease
      exact (ih _ decrease hwv rfl).tail edge

private theorem named_sink {n : ℕ} {G : Net n} (hg : rooted G) (i : Fin n) :
    G.leaf i ∈ G.verts ∧ outs G.arcs (G.leaf i) = ∅ := by
  have h : G.leaf i ∈ Finset.univ.image G.leaf := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [hg.2.2.2.2.2.2] at h
  exact Finset.mem_filter.mp h

private theorem cluster_sink {n : ℕ} {G : Net n} (hg : rooted G) (i : Fin n) :
    cluster G (G.leaf i) = {i} := by
  classical
  ext j
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro path
    rcases path.cases_head with eq | ⟨w, hw, _⟩
    · exact (hg.2.2.1 eq).symm
    · have mem := mem_outs.mpr hw
      rw [(named_sink hg i).2] at mem
      exact (Finset.notMem_empty _ mem).elim
  · rintro rfl
    exact .refl

private theorem cluster_root {n : ℕ} {G : Net n} (hg : rooted G) : cluster G G.root = Finset.univ := by
  classical
  ext i
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact root_reaches_all hg (named_sink hg i).1

private theorem distinct_root_sink_class {n : ℕ} {G : Net n} (hn : 2 ≤ n) (hg : rooted G) (i : Fin n) :
    headOf G G.root ≠ headOf G (G.leaf i) := by
  intro eq
  have clusters : cluster G G.root = cluster G (G.leaf i) :=
    (head_cluster hg hg.2.1).symm.trans (by rw [eq]; exact head_cluster hg (named_sink hg i).1)
  rw [cluster_root hg, cluster_sink hg] at clusters
  have eqCard := congrArg Finset.card clusters
  simp at eqCard
  omega

/-- Compression keeps the root and every named sink in different classes when there are at least two sinks. -/
theorem terminal_classes_injective {n : ℕ} {G : Net n} (hn : 2 ≤ n) (hg : rooted G) :
    Set.InjOn (headOf G) (↑(insert G.root (Finset.univ.image G.leaf)) : Set ℕ) := by
  intro u hu v hv eq
  change u ∈ insert G.root (Finset.univ.image G.leaf) at hu
  change v ∈ insert G.root (Finset.univ.image G.leaf) at hv
  rcases Finset.mem_insert.mp hu with rfl | hu <;> rcases Finset.mem_insert.mp hv with rfl | hv
  · rfl
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (distinct_root_sink_class hn hg i eq).elim
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact (distinct_root_sink_class hn hg i eq.symm).elim
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have clusters : cluster G (G.leaf i) = cluster G (G.leaf j) :=
      (head_cluster hg (named_sink hg i).1).symm.trans (by rw [eq]; exact head_cluster hg (named_sink hg j).1)
    rw [cluster_sink hg, cluster_sink hg] at clusters
    exact congrArg G.leaf (Finset.singleton_inj.mp clusters)

end TerminalCompression
