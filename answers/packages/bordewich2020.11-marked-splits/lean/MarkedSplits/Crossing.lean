module

public import MarkedSplits.Lifts

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}
variable {s : Paint} {π : V → V} {i j : Fin 4}

theorem Coherent.incidence (hs : Coherent P H s π) (hc : compact P H)
    (he : e ∈ incoming H s π v) :
    π e.1 ∈ pre H.G.arcs v ∧ e.2 ∈ copies H s v := by
  obtain ⟨he,hv⟩ := mem_filter.mp he
  rw [← hv]
  exact ⟨mem_pre.mpr (hs.arc hc he).1,(hs.arc hc he).2.2⟩

theorem Coherent.local_unique (hs : Coherent P H s π) (hc : compact P H)
    {f : Arc} (he : e ∈ incoming H s π v) (hf : f ∈ incoming H s π v)
    (hp : π e.1 = π f.1) (hw : e.2 = f.2) : e = f := by
  refine Prod.ext (hs.same_pre hc (mem_filter.mp he).1 ?_ hp) hw
  rw [hw]
  exact (mem_filter.mp hf).1

private theorem colour_cap (hs : Coherent P H s π) (hc : compact P H)
    (v : V) (C : Finset (Fin 4)) (h : ∀ e ∈ incoming H s π v, ∃ i ∈ C, e ∈ wires H s i) :
    (incoming H s π v).card ≤ C.card := by
  let col (e : Arc) := if he : e ∈ incoming H s π v then (h e he).choose else 0
  have hg (e : Arc) (he : e ∈ incoming H s π v) :
      col e ∈ C ∧ e ∈ wires H s (col e) := by
    simp only [col,dite_eq_left he]
    exact (h e he).choose_spec
  refine card_le_card_of_injOn col (fun e he => (hg e he).1) ?_
  intro e he f hf hcol
  have hw := (hg e he).2
  rw [hcol] at hw
  obtain ⟨h₁,_,h₂⟩ := hs.wire hc hw
  obtain ⟨h₃,_,h₄⟩ := hs.wire hc (hg f hf).2
  have hq : π e.2 = π f.2 := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
  rw [hq] at h₁ h₂
  have ht : thin (H.paths (col f)) := hc.single _
  exact hs.local_unique hc he hf (ht.parent h₁ h₃) (h₂.symm.trans h₄)

theorem Coherent.four (hs : Coherent P H s π) (hc : compact P H) (v : V) :
    (incoming H s π v).card ≤ 4 := by
  rw [← card_fin 4]
  apply colour_cap hs hc
  intro e he
  obtain ⟨i,hi⟩ := mem_arcs.mp (mem_filter.mp he).1
  exact ⟨i,mem_univ _,hi⟩

theorem Coherent.three (hs : Coherent P H s π) (hc : compact P H)
    (hp : protectedArm H s v) : (incoming H s π v).card ≤ 3 := by
  obtain ⟨p,i,j,hne,hm,hv⟩ := hp
  have heq := (hs.ports i j _ hm).mpr hv
  dsimp only at heq
  have hcard : (univ.erase j).card = 3 := by simp
  rw [← hcard]
  apply colour_cap hs hc
  intro e he
  obtain ⟨a,ha⟩ := mem_arcs.mp (mem_filter.mp he).1
  by_cases he' : a = j
  · subst a
    refine ⟨i,mem_erase.mpr ⟨hne,mem_univ _⟩,mem_wires.mpr ⟨p,v,(mem_inter.mp hm).1,?_⟩⟩
    obtain ⟨h₁,h₂,h₃⟩ := hs.wire hc ha
    rw [(mem_filter.mp he).2] at h₁ h₃
    have ht : thin (H.paths j) := hc.single _
    rw [heq,hv,ht.parent (mem_inter.mp hm).2 h₁,h₂,h₃]
  exact ⟨a,mem_erase.mpr ⟨he',mem_univ _⟩,ha⟩

private theorem thin_arm (hs : Coherent P H s π) (hc : compact P H) (hp : p ∈ pre H.G.arcs v)
    (hmono : ¬ ∃ i j, i ≠ j ∧ (p,v) ∈ H.paths i ∩ H.paths j) :
    ((incoming H s π v).filter fun e => π e.1 = p).card ≤ 1 := by
  obtain ⟨i,hi⟩ := hc.used (mem_pre.mp hp)
  have same (e : Arc) (he : e ∈ incoming H s π v) (h : π e.1 = p) :
      e.2 = s i v := by
    obtain ⟨j,hj⟩ := mem_arcs.mp (mem_filter.mp he).1
    obtain ⟨h₁,_,h₂⟩ := hs.wire hc hj
    rw [h,(mem_filter.mp he).2] at h₁
    rw [(mem_filter.mp he).2] at h₂
    have hij : i = j := by
      by_contra hne
      exact hmono ⟨i,j,hne,mem_inter.mpr ⟨hi,h₁⟩⟩
    rw [hij,h₂]
  refine card_le_one_iff.mpr ?_
  intro e f he hf
  obtain ⟨he,hp⟩ := mem_filter.mp he
  obtain ⟨hf,hq⟩ := mem_filter.mp hf
  exact hs.local_unique hc he hf (hp.trans hq.symm) ((same e he hp).trans (same f hf hq).symm)

theorem local_crossing {P : Profile} {H : Coloured} {s : Paint} {π : V → V} {v : V}
    (hc : compact P H) (hs : Coherent P H s π) (hv : v ∈ H.G.vertices)
    (hbad : (pre H.G.arcs v).card + (copies H s v).card < (incoming H s π v).card + 1) :
    v ∈ conflicts H ∧ (copies H s v).card = 2 ∧
      (incoming H s π v).card = 4 ∧ ¬ protectedArm H s v := by
  have hp := hc.positive_copies hv s
  have h₁ : 2 ≤ (pre H.G.arcs v).card := by
    by_contra hn
    have hle : (incoming H s π v).card ≤ (copies H s v).card := by
      refine card_le_card_of_injOn Prod.snd
        (fun _ he => (hs.incidence hc he).2) ?_
      intro e he f hf hq
      exact hs.local_unique hc he hf (card_le_one_iff.mp (Nat.le_of_not_gt hn)
        (hs.incidence hc he).1 (hs.incidence hc hf).1) hq
    by_cases hzero : (pre H.G.arcs v).card = 0
    · have hnone : (incoming H s π v).card = 0 := by
        rw [card_eq_zero]
        exact eq_empty_of_forall_notMem fun e he =>
          (card_pos.mpr ⟨_,(hs.incidence hc he).1⟩).ne' hzero
      omega
    omega
  have h₂ : 2 ≤ (copies H s v).card := by
    by_contra hn
    have hle : (incoming H s π v).card ≤ (pre H.G.arcs v).card := by
      refine card_le_card_of_injOn (fun e => π e.1)
        (fun _ he => (hs.incidence hc he).1) ?_
      intro e he f hf hq
      exact hs.local_unique hc he hf hq (card_le_one_iff.mp (Nat.le_of_not_gt hn)
        (hs.incidence hc he).2 (hs.incidence hc hf).2)
    omega
  have hm := hs.four hc v
  refine ⟨mem_filter.mpr ⟨hv,by omega,?_⟩,by omega,by omega,fun h => ?_⟩
  · intro p hp
    by_contra hn
    have hsmall := thin_arm hs hc hp hn
    have hother : ((incoming H s π v).filter fun e => ¬ π e.1 = p).card ≤
        (copies H s v).card := by
      have hcap : ((pre H.G.arcs v).erase p).card ≤ 1 := by
        have := card_erase_add_one hp
        omega
      refine card_le_card_of_injOn Prod.snd
        (fun _ he => (hs.incidence hc (mem_filter.mp he).1).2) ?_
      intro e he f hf hq
      obtain ⟨he,hpe⟩ := mem_filter.mp he
      obtain ⟨hf,hpf⟩ := mem_filter.mp hf
      exact hs.local_unique hc he hf (card_le_one_iff.mp hcap
        (mem_erase.mpr ⟨hpe,(hs.incidence hc he).1⟩)
        (mem_erase.mpr ⟨hpf,(hs.incidence hc hf).1⟩)) hq
    have := card_filter_add_card_filter_not (s := incoming H s π v) (fun e => π e.1 = p)
    omega
  have := hs.three hc h
  omega

theorem conflict_cap {P : Profile} {H : Coloured} (hc : compact P H) :
    (conflicts H).card ≤ rank H.G := by
  refine (card_le_card ?_).trans (reticulations_bounded_by_rank H.G hc.root_mem
    (fun e he => (hc.ends e he).2) hc.root_empty ?_)
  · intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.1.ge⟩
  intro v hv hn
  have hp := (hc.degree hv).1
  rwa [ite_eq_right hn] at hp

theorem Coherent.vertex_sum (hs : Coherent P H s π) :
    ∑ v ∈ H.G.vertices, (copies H s v).card = (splitGraph H s).G.vertices.card := by
  symm
  apply card_biUnion
  intro a ha b hb hne
  exact disjoint_left.mpr fun _ h₁ h₂ =>
    hne ((hs.proj ha h₁).symm.trans (hs.proj hb h₂))

theorem Coherent.edge_sum (hs : Coherent P H s π) (hc : compact P H) :
    ∑ v ∈ H.G.vertices, (incoming H s π v).card = (splitGraph H s).G.arcs.card := by
  symm
  apply card_eq_sum_card_fiberwise (f := fun e : Arc => π e.2)
  intro e he
  exact (hc.ends _ (hs.arc hc he).1).2

theorem splitting_defect {P : Profile} {H : Coloured} {s : Paint} {π : V → V}
    (hc : compact P H) (hs : Coherent P H s π) :
    rank (splitGraph H s).G ≤ rank H.G + (exposed H s).card := by
  have hle (v : V) (hv : v ∈ H.G.vertices) :
      (incoming H s π v).card + 1 ≤ (pre H.G.arcs v).card + (copies H s v).card +
        (if v ∈ exposed H s then 1 else 0) := by
    by_cases hbad : (pre H.G.arcs v).card + (copies H s v).card < (incoming H s π v).card + 1
    · obtain ⟨hconf,h₂,h₄,hn⟩ := local_crossing hc hs hv hbad
      have hd := (mem_filter.mp hconf).2.1
      rw [ite_eq_left (show v ∈ exposed H s from mem_filter.mpr ⟨hconf,hn⟩)]
      omega
    omega
  have hsum := sum_le_sum hle
  have hunit : ∑ _ ∈ H.G.vertices, (1 : ℕ) = H.G.vertices.card := by simp
  have hpre : ∑ v ∈ H.G.vertices, (pre H.G.arcs v).card = H.G.arcs.card :=
    sum_pre fun e he => (hc.ends _ he).2
  have hsub : exposed H s ⊆ H.G.vertices :=
    fun _ he => (mem_filter.mp (mem_filter.mp he).1).1
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hs.vertex_sum,hs.edge_sum hc,
    hpre,hunit,count_indicator hsub] at hsum
  unfold rank
  omega

theorem splitting_rank {P : Profile} {H : Coloured} {s : Paint} {π : V → V}
    (hc : compact P H) (hs : Coherent P H s π) (hh : covered H s) :
    rank (splitGraph H s).G ≤ rank H.G := by
  have hem : exposed H s = ∅ := eq_empty_of_forall_notMem fun _ hv =>
    (mem_filter.mp hv).2 (hs.protected hh (mem_filter.mp hv).1)
  simpa only [hem,card_empty,Nat.add_zero] using splitting_defect hc hs

end MarkedSplits
