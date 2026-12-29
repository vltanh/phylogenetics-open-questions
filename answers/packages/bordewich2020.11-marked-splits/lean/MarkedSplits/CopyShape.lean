module

public import MarkedSplits.Crossing
public import MarkedSplits.Pruning

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}
variable {s : Paint} {π : V → V} {i j : Fin 4}

theorem lift_path (s : Paint) (hp : reaches (H.paths i) a b) :
    reaches (wires H s i) (s i a) (s i b) := by
  refine reaches.map _ ?_ hp
  exact fun x y he => reaches.one (mem_wires.mpr ⟨x,y,he,rfl⟩)

theorem Coherent.original_path (hs : Coherent P H s π) (hc : compact P H)
    (hp : reaches (wires H s i) a b) : reaches (H.paths i) (π a) (π b) :=
  reaches.map _ (fun _ _ he => reaches.one (hs.wire hc he).1) hp

theorem Coherent.desc_copy (hs : Coherent P H s π) (hc : compact P H)
    (i : Fin 4) (hv : v ∈ H.G.vertices) :
    desc (wires H s i) P.taxa (s i v) = desc (H.paths i) P.taxa v := by
  ext x
  simp only [desc,mem_filter]
  apply and_congr_right
  intro hx
  have ht := tip_iff.mpr hx
  constructor
  · intro h
    simpa only [hs.projection i v hv,hs.tip_eq hc ht] using hs.original_path hc h
  intro h
  simpa only [hs.fixed i _ ht] using lift_path s h

theorem Coherent.display (hs : Coherent P H s π) (hc : compact P H) (i : Fin 4) :
    clades (splitGraph H s).G (wires H s i) P.taxa = P.rows i := by
  rw [← hc.row i]
  ext C
  simp only [clades,mem_filter,mem_image]
  refine and_congr_left fun hd => ?_
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨v,hv,hcopy⟩ := mem_vertices.mp hw
    have hπ := hs.proj hv hcopy
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two hd.1)
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    have hfix : s i v = w := by
      rw [← hπ]
      rcases Relation.ReflTransGen.cases_head hp with he|⟨z,he,_⟩
      · rw [he,hs.tip_eq hc (tip_iff.mpr hx),hs.fixed _ _ (tip_iff.mpr hx)]
      exact (hs.wire hc he).2.1
    exact ⟨v,hv,(hs.desc_copy hc i hv).symm.trans (by rw [hfix])⟩
  rintro ⟨v,hv,rfl⟩
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two hd.1)
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  have hroot : reaches (H.paths i) H.G.root v := by
    rcases Relation.ReflTransGen.cases_head hp with he|⟨z,he,_⟩
    · rw [he]; exact hc.root_tip i hx
    exact (hc.image i he).2.1
  exact ⟨s i v,mem_vertices.mpr ⟨v,hv,mem_copies.mpr ⟨i,hroot,rfl⟩⟩,hs.desc_copy hc i hv⟩

theorem Coherent.wire_thin (hs : Coherent P H s π) (hc : compact P H) (i : Fin 4) :
    thin (wires H s i) := by
  intro v
  refine card_le_one_iff.mpr ?_
  intro a b ha hb
  obtain ⟨he,h₁,_⟩ := hs.wire hc (mem_pre.mp ha)
  obtain ⟨hf,h₂,_⟩ := hs.wire hc (mem_pre.mp hb)
  have ht : thin (H.paths i) := hc.single i
  exact h₁.symm.trans ((congrArg (s i) (ht.parent he hf)).trans h₂)

theorem Coherent.support (hs : Coherent P H s π) (hc : compact P H)
    (he : e ∈ wires H s i) :
    (pre (wires H s i) e.2).card = 1 ∧ reaches (wires H s i) H.G.root e.1 ∧
      ∃ x ∈ P.taxa, reaches (wires H s i) e.2 (.inl x) := by
  have hdeg := Nat.le_antisymm (hs.wire_thin hc i e.2)
    (card_pos.mpr ⟨e.1,mem_pre.mpr (show (e.1,e.2) ∈ wires H s i from he)⟩)
  obtain ⟨hm,h₁,h₂⟩ := hs.wire hc he
  obtain ⟨_,hr,x,hx,hp⟩ := hc.image i hm
  refine ⟨hdeg,?_,x,hx,?_⟩
  · simpa only [hs.base,h₁] using lift_path s hr
  simpa only [hs.fixed _ _ (tip_iff.mpr hx),h₂] using lift_path s hp

theorem Coherent.copy_out (hs : Coherent P H s π) (hc : compact P H) (w : V) :
    (post (splitGraph H s).G.arcs w).card ≤ (post H.G.arcs (π w)).card := by
  refine card_le_card_of_injOn π ?_ ?_
  · exact fun _ he => mem_post.mpr (hs.arc hc (mem_post.mp he)).1
  exact fun _ he _ hf h => hs.same_post hc (mem_post.mp he) (mem_post.mp hf) h

theorem Coherent.follow (hs : Coherent P H s π) (hc : compact P H)
    (hw : w ∈ (splitGraph H s).G.vertices) (hn : w ∉ tips P.taxa) :
    0 < (post (splitGraph H s).G.arcs w).card := by
  obtain ⟨v,hv,hw⟩ := mem_vertices.mp hw
  obtain ⟨i,hr,rfl⟩ := mem_copies.mp hw
  have ht : v ∉ tips P.taxa := by
    intro ht
    exact hn ((hs.fixed i _ ht).symm ▸ ht)
  by_cases hroot : v = H.G.root
  · subst v
    have hd := (hc.degree hc.root_mem).2
    rw [ite_eq_left rfl] at hd
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (post H.G.arcs H.G.root).card by omega)
    obtain ⟨j,hj⟩ := hc.used (mem_post.mp hu)
    rw [hs.base i,← hs.base j]
    exact card_pos.mpr ⟨_,mem_post.mpr (mem_arcs.mpr ⟨j,mem_wires.mpr ⟨_,_,hj,rfl⟩⟩)⟩
  obtain ⟨a,_,ha⟩ := hr.incoming hroot
  obtain ⟨x,hx,hp⟩ := (hc.image i ha).2.2
  rcases Relation.ReflTransGen.cases_head hp with he|⟨b,he,_⟩
  · change v = .inl x at he
    exact (ht (he.symm ▸ tip_iff.mpr hx)).elim
  exact card_pos.mpr ⟨_,mem_post.mpr (mem_arcs.mpr ⟨i,mem_wires.mpr ⟨_,_,he,rfl⟩⟩)⟩

private theorem copy_degree (hs : Coherent P H s π) (hc : compact P H)
    (w : V) (hw : w ∈ (splitGraph H s).G.vertices) :
    let E := (splitGraph H s).G.arcs
    (if w = H.G.root then (pre E w).card = 0 else 1 ≤ (pre E w).card) ∧
    (post E w).card ≤ 2 ∧
    (if w = H.G.root then (post E w).card = 1 else
      (post E w).card = 0 ↔ w ∈ tips P.taxa) := by
  obtain ⟨v,hv,hw'⟩ := mem_vertices.mp hw
  have hπ := hs.proj hv hw'
  have hle := hs.copy_out hc w
  rw [(hc.degree (hπ.symm ▸ hv)).2] at hle
  by_cases he : w = H.G.root
  · subst w
    rw [hs.base_eq hc,ite_eq_left rfl] at hle
    have hp := hs.follow hc hw hc.not_tip
    have hpre : (pre (splitGraph H s).G.arcs H.G.root).card = 0 := by
      rw [card_eq_zero]
      refine eq_empty_of_forall_notMem fun u hu => ?_
      have hm : (π u,π H.G.root) ∈ H.G.arcs := (hs.arc hc (mem_pre.mp hu)).1
      exact hc.no_root hm (hs.base_eq hc)
    simp only [ite_true,hpre,true_and]
    exact ⟨by omega,by omega⟩
  simp only [ite_eq_right he]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,hr,rfl⟩ := mem_copies.mp hw'
    have hv' : v ≠ H.G.root := fun h => he (h ▸ hs.base i)
    obtain ⟨u,_,hu⟩ := hr.incoming hv'
    exact card_pos.mpr ⟨_,mem_pre.mpr (mem_arcs.mpr ⟨i,mem_wires.mpr ⟨_,_,hu,rfl⟩⟩)⟩
  · split_ifs at hle <;> omega
  refine ⟨fun hz => by_contra fun hn => (hs.follow hc hw hn).ne' hz,fun ht => ?_⟩
  rw [hs.tip_eq hc ht,ite_eq_right he,ite_eq_left ht] at hle
  exact Nat.eq_zero_of_le_zero hle

theorem splitting_display {P : Profile} {H : Coloured} {s : Paint} {π : V → V}
    (hc : compact P H) (hs : Coherent P H s π) : shape P (splitGraph H s) := by
  refine ⟨mem_vertices.mpr ⟨_,hc.root_mem,mem_copies.mpr ⟨0,.refl,hs.base 0⟩⟩,
    hc.not_tip,?_,?_,?_,copy_degree hs hc,fun _ he => mem_arcs.mp he,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_vertices.mpr ⟨_,hc.tip_mem (tip_iff.mpr hx),mem_copies.mpr
      ⟨0,hc.root_tip 0 hx,hs.fixed _ _ (tip_iff.mpr hx)⟩⟩
  · intro e he
    obtain ⟨hm,h₁,h₂⟩ := hs.arc hc he
    exact ⟨mem_vertices.mpr ⟨_,(hc.ends _ hm).1,h₁⟩,mem_vertices.mpr ⟨_,(hc.ends _ hm).2,h₂⟩⟩
  · obtain ⟨t,ht⟩ := hc.acyclic
    exact ⟨t ∘ π,fun _ he => ht _ (hs.arc hc he).1⟩
  intro i
  refine ⟨fun _ he => mem_arcs.mpr ⟨i,he⟩,?_,fun _ he => hs.support hc he,hs.display hc i⟩
  intro x hx
  change reaches (wires H s i) H.G.root (.inl x)
  simpa only [hs.base,hs.fixed _ _ (tip_iff.mpr hx)] using lift_path s (hc.root_tip i hx)

theorem crossing_reconstruction {P : Profile} {H : Coloured} {s : Paint} {π : V → V}
    (hc : compact P H) (hs : Coherent P H s π) (hh : covered H s) :
    shape P (splitGraph H s) ∧ rank (splitGraph H s).G ≤ rank H.G := by
  exact ⟨splitting_display hc hs,splitting_rank hc hs hh⟩

end MarkedSplits
