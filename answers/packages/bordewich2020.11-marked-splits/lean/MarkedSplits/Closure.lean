module

public import MarkedSplits.Ports
public import MarkedSplits.CopyShape

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}
variable {s : Paint} {π : V → V} {i j : Fin 4}
variable {D : Instructions} {L : Position}

@[simp] theorem actual_slot (L : Position) (i : Fin 4) (v : V) :
    actual L (slot L i v) = v := (L i).symm_apply_apply _

theorem Accurate.link (h : Accurate P H D L) (he : (a,b) ∈ D.edges i) :
    (actual L (i,a),actual L (i,b)) ∈ H.paths i := by
  rw [h.trace] at he
  obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp he
  have hx : L i x = a := (Prod.mk.inj he).1
  have hy : L i y = b := (Prod.mk.inj he).2
  simpa only [actual,← hx,← hy,Equiv.symm_apply_apply] using hm

private theorem apply_move (L : Position) (i : Fin 4) (a b : V) :
    move L i (actual L (i,a),actual L (i,b)) = (a,b) := by
  simp [move,actual]

theorem closure_sound {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    {a b : Slot} (h : Accurate P H D L) (hab : Joined D a b) :
    actual L a = actual L b := by
  induction hab with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | seed hm => exact h.honest _ _ hm
  | up he hf hp _ ih =>
    refine (h.inPort _ _ _ (h.link he) _ (h.link hf) ih).mp ?_
    simpa only [apply_move] using hp
  | down he hf hp _ ih =>
    refine (h.outPort _ _ _ (h.link he) _ (h.link hf) ih).mp ?_
    simpa only [apply_move] using hp

theorem Accurate.along (h : Accurate P H D L) (he : (a,b) ∈ H.paths i ∩ H.paths j) :
    Joined D (slot L i a) (slot L j a) ↔ Joined D (slot L i b) (slot L j b) := by
  obtain ⟨hi,hj⟩ := mem_inter.mp he
  have hi' : (L i a,L i b) ∈ D.edges i := by
    rw [h.trace]
    exact mem_image_of_mem (move L i) hi
  have hj' : (L j a,L j b) ∈ D.edges j := by
    rw [h.trace]
    exact mem_image_of_mem (move L j) hj
  exact ⟨Joined.down hi' hj' ((h.outPort _ _ _ hi _ hj rfl).mpr rfl),
    Joined.up hi' hj' ((h.inPort _ _ _ hi _ hj rfl).mpr rfl)⟩

private def cluster (D : Instructions) (L : Position) (i : Fin 4) (v : V) : Finset (Fin 4) :=
  univ.filter fun j => Joined D (slot L i v) (slot L j v)

private theorem home (D : Instructions) (L : Position) (i : Fin 4) (v : V) :
    (cluster D L i v).Nonempty :=
  ⟨i,mem_filter.mpr ⟨mem_univ _,.refl _⟩⟩

private def representativeColour (D : Instructions) (L : Position) (i : Fin 4) (v : V) : Fin 4 :=
  (cluster D L i v).min' (home D L i v)

private theorem rep_eq (D : Instructions) (L : Position) (i j : Fin 4) (v : V) :
    representativeColour D L i v = representativeColour D L j v ↔
      Joined D (slot L i v) (slot L j v) := by
  have hm (k : Fin 4) : Joined D (slot L k v) (slot L (representativeColour D L k v) v) :=
    (mem_filter.mp (min'_mem _ (home D L k v))).2
  constructor
  · intro he
    have hi := hm i
    rw [he] at hi
    exact hi.trans (hm j).symm
  intro he
  have hsub : cluster D L i v = cluster D L j v := by
    ext k
    simp only [cluster,mem_filter,mem_univ,true_and]
    exact ⟨Joined.trans he.symm,Joined.trans he⟩
  unfold representativeColour
  exact le_antisymm (min'_le _ _ (hsub.symm ▸ min'_mem _ (home D L j v)))
    (min'_le _ _ (hsub ▸ min'_mem _ (home D L i v)))

private def key : V → ℕ
  | .inl n => 2*n
  | .inr n => 2*n+1

private def tag (G : Graph) (v : V) (i : Fin 4) : V :=
  .inr (key G.root + 1 + 4*key v + i.val)

private theorem tag_eq (G : Graph) (v w : V) (i j : Fin 4) :
    tag G v i = tag G w j ↔ v = w ∧ i = j := by
  constructor
  · intro h
    have hn := Sum.inr.inj h
    have hkey : key v = key w := by omega
    refine ⟨?_,Fin.ext (by omega)⟩
    cases v <;> cases w <;> simp only [key] at hkey <;> simp <;> omega
  rintro ⟨rfl,rfl⟩
  rfl

private theorem tag_free (G : Graph) (X : Finset ℕ) (v : V) (i : Fin 4) :
    tag G v i ∉ insert G.root (tips X) := by
  have hn : tag G v i ≠ G.root := by
    intro he
    have hk := congrArg key he
    simp only [tag,key] at hk
    omega
  simp [hn,show tag G v i ∉ tips X by simp [tag,tips]]

private def paint (P : Profile) (H : Coloured) (D : Instructions) (L : Position) : Paint :=
  fun i v => if v ∈ insert H.G.root (tips P.taxa) then v
    else tag H.G v (representativeColour D L i v)

private theorem paint_equal (h : Accurate P H D L) :
    realization D L (paint P H D L) := by
  intro i j v w
  constructor
  · intro he
    unfold paint at he
    split_ifs at he with hv hw hw
    · subst w;exact Joined.seed (h.labels _ hv i j)
    · exact (tag_free _ _ _ _ (he ▸ hv)).elim
    · exact (tag_free _ _ _ _ (he.symm ▸ hw)).elim
    obtain ⟨rfl,he⟩ := (tag_eq _ _ _ _ _).mp he
    exact (rep_eq _ _ _ _ _).mp he
  intro he
  have hv : v = w := by simpa only [actual_slot] using closure_sound h he
  subst w
  unfold paint
  rw [(rep_eq _ _ _ _ _).mpr he]

theorem closure_partition {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (h : Accurate P H D L) :
    ∃ s π, realization D L s ∧ Coherent P H s π := by
  let s := paint P H D L
  have hr : realization D L s := paint_equal h
  have hinj (v w : V) (i j : Fin 4) (he : s i v = s j w) : v = w := by
    simpa only [actual_slot] using closure_sound h ((hr _ _ _ _).mp he)
  let proj (w : V) := if hex : ∃ v, ∃ i, s i v = w then hex.choose else w
  have hp (i : Fin 4) (v : V) : proj (s i v) = v := by
    have hm : ∃ w, ∃ j, s j w = s i v := ⟨v,i,rfl⟩
    simp only [proj,dite_eq_left hm]
    obtain ⟨j,hj⟩ := hm.choose_spec
    exact hinj _ _ _ _ hj
  refine ⟨s,proj,hr,⟨?_,?_,fun i v _ => hp i v,?_⟩⟩
  · intro i; simp [s,paint]
  · intro i v hv; simp [s,paint,hv]
  · rintro i j ⟨a,b⟩ he
    rw [hr,hr]
    exact h.along he

theorem port_defect {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (hc : compact P H) (h : Accurate P H D L) :
    ∃ s, realization D L s ∧ shape P (splitGraph H s) ∧
      rank (splitGraph H s).G ≤ rank H.G + (unresolved H D L).card := by
  obtain ⟨s,π,hr,hs⟩ := closure_partition h
  have he : exposed H s = unresolved H D L := by
    ext v
    rw [exposed,mem_filter,unresolved,mem_filter]
    unfold realization at hr
    simp only [protectedArm,hr]
  refine ⟨s,hr,splitting_display hc hs,?_⟩
  rw [← he]
  exact splitting_defect hc hs

theorem realize_slots {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (h : Faithful P H D L) :
    ∃ s π, realization D L s ∧ Coherent P H s π ∧ covered H s := by
  obtain ⟨s,π,hr,hs⟩ := closure_partition h.toAccurate
  refine ⟨s,π,hr,hs,?_⟩
  intro v hv
  obtain ⟨p,i,j,w,hne,hm,he,hp⟩ := h.hit v hv
  exact ⟨p,i,j,w,hne,hm,(hr _ _ _ _).mpr he,hp⟩

theorem port_reconstruction {P : Profile} {H : Coloured} {D : Instructions} {L : Position}
    (hc : compact P H) (h : Faithful P H D L) :
    ∃ s, realization D L s ∧ shape P (splitGraph H s) ∧
      rank (splitGraph H s).G ≤ rank H.G := by
  obtain ⟨s,π,hr,hs,hh⟩ := realize_slots h
  exact ⟨s,hr,crossing_reconstruction hc hs hh⟩

end MarkedSplits
