module

public import RepresentativeLadder.Network
import all RepresentativeLadder.Network

namespace RepresentativeLadder

variable {V X : Type} {G : Network V X} {e : V → V → Prop}

private theorem reaches (g : Normal G) (sub : ∀ x y, e x y → G.arc x y)
    (pred : ∀ y, y ≠ G.root → ∃ x, e x y) (y : V) : below e G.root y := by
  induction y using (measure G.rank).wf.induction with
  | h y ih =>
    by_cases hy : y = G.root
    · rw [hy]
    obtain ⟨x,hx⟩ := pred y hy
    exact .tail (ih x (g.increasing x y (sub x y hx))) hx

private theorem allReach (g : Normal G) (y : V) : below G.arc G.root y := by
  apply reaches g (fun _ _ h => h) _ y
  intro v hv
  rcases g.degrees v hv with ⟨⟨x,hx⟩,_⟩ | ⟨⟨x,z,h,hx⟩,_⟩
  · exact ⟨x,(hx x).mpr rfl⟩
  · exact ⟨x,(hx x).mpr (.inl rfl)⟩

private theorem port (g : Normal G) {u : V} (h : G.arc G.root u) (p : V)
    (hp : below G.arc p u) : p = G.root ∨ p = u := by
  cases hp with
  | refl => exact .inr rfl
  | @tail z _ path arc =>
    have hz : z = G.root := by
      by_contra hne
      exact g.incomparable _ _ _ h arc (Ne.symm hne) (allReach g z)
    subst z
    cases path with
    | refl => exact .inl rfl
    | tail _ a => exact False.elim (g.source _ a)

private def confined (G : Network V X) (u y : V) : Prop :=
  ∀ p, below G.arc p y → p = G.root ∨ below G.arc u p

private theorem anchorExists [Fintype V] (g : Normal G) {u : V} (hu : G.arc G.root u) :
    ∃ a, confined G u (G.leaf a) := by
  classical
  have base : confined G u u := by
    intro p hp
    rcases port g hu _ hp with h|rfl
    · exact .inl h
    · exact .inr .refl
  have next (v w : V) (hv : confined G u v) (ne : v ≠ G.root) (hw : G.arc v w) :
      ∃ t, confined G u t ∧ G.rank v < G.rank t ∧ t ≠ G.root := by
    obtain ⟨t,ht⟩ := g.treeChild _ _ hw
    have a := (ht v).mpr rfl
    have b := (hv v .refl).resolve_left ne
    refine ⟨t, ?_, g.increasing _ _ a, ?_⟩
    · intro p hp
      cases hp with
      | refl => exact .inr (.tail b a)
      | @tail z _ path arc =>
        have hz := (ht z).mp arc
        subst z
        exact hv _ path
    · rintro rfl
      exact g.source _ a
  let S := Finset.univ.filter (fun y => confined G u y ∧ y ≠ G.root)
  have mem (v : V) : v ∈ S ↔ confined G u v ∧ v ≠ G.root := by simp [S]
  have hn : u ≠ G.root := fun e => g.source _ (e ▸ hu)
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image S G.rank ⟨u,(mem u).mpr ⟨base,hn⟩⟩
  obtain ⟨hc,ne⟩ := (mem v).mp hv
  have sink : ∀ w, ¬ G.arc v w := by
    intro w hw
    obtain ⟨t,h,lt',ne'⟩ := next v w hc ne hw
    exact lt'.not_ge (hm t ((mem t).mpr ⟨h,ne'⟩))
  obtain ⟨a,ha⟩ := (g.sinks _).mp sink
  exact ⟨a,by rw [ha];exact hc⟩

private theorem notRoot (g : Normal G) (a : X) : G.leaf a ≠ G.root := by
  intro he
  obtain ⟨x,_,_,hx⟩ := g.split
  exact (g.sinks _).mpr ⟨a,he⟩ x ((hx x).mpr (.inl rfl))

private theorem apart (g : Normal G) {u v : V} (hu : G.arc G.root u)
    (hv : G.arc G.root v) (ne : u ≠ v) {a b : X}
    (ha : confined G u (G.leaf a)) (hb : confined G v (G.leaf b))
    (z : V) (hza : below G.arc z (G.leaf a)) (hzb : below G.arc z (G.leaf b)) :
    z = G.root := by
  by_contra hz
  have uz := (ha z hza).resolve_left hz
  have vu := (hb u (uz.trans hzb)).resolve_left (fun e => g.source _ (e ▸ hu))
  exact ne (by
    rcases port g hu _ vu with h | h
    · exact False.elim (g.source _ (h ▸ hv))
    · exact h.symm)

public theorem missing_pair {V X : Type} [Fintype V] (G : Network V X) (g : Normal G) :
    ∃ a b : X, a ≠ b ∧ ∀ c, ¬ shows G a b c ∧ ¬ shows G b a c := by
  obtain ⟨u,v,ne,split⟩ := g.split
  have hu := (split u).mpr (.inl rfl)
  have hv := (split v).mpr (.inr rfl)
  obtain ⟨a,ha⟩ := anchorExists g hu
  obtain ⟨b,hb⟩ := anchorExists g hv
  have same := apart g hu hv ne ha hb
  refine ⟨a,b,?_,?_⟩
  · rintro rfl
    exact notRoot g a (same _ .refl .refl)
  · intro c
    have miss (e : V → V → Prop) (h : Switching G e) (z : V)
        (hx : below e z (G.leaf a)) (hy : below e z (G.leaf b)) : below e z (G.leaf c) := by
      have lift' {x y : V} (p : below e x y) : below G.arc x y := by
        induction p with
        | refl => exact .refl
        | tail _ t ih => exact .tail ih (h.1 _ _ t)
      rw [same z (lift' hx) (lift' hy)]
      apply reaches g h.1
      intro y hne
      obtain ⟨p,hp⟩ := h.2 _ hne
      exact ⟨p,(hp _).mpr rfl⟩
    constructor <;> rintro ⟨e,h,z,hx,hy,hn⟩
    · exact hn (miss e h z hx hy)
    · exact hn (miss e h z hy hx)

end RepresentativeLadder
