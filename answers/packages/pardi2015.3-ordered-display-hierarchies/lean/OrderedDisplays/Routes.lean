module

public import OrderedDisplays.NetworkModel
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X : Type} {G F : Graph X} {u v w : Node X} {a b : Arc X}
  {p q r s : Route X} {i j k : Key X} {d l : ℝ} {z : Option (Node X)}

lemma self_suffix (p : Route X) : p <:+ p := ⟨[],rfl⟩

lemma bottom_suffix (p : Route X) : ([] : Route X) <:+ p := ⟨p,by simp⟩

lemma suffix_split (h : p <:+ q) :
    p = q ∨ ∃ c : Step X, c::p <:+ q := by
  obtain ⟨r,rfl⟩ := h
  induction r with
  | nil => exact .inl rfl
  | cons c r ih =>
    rcases ih with he|⟨x,hx⟩
    · exact .inr ⟨c,by rw [List.cons_append,← he]⟩
    · exact .inr ⟨x,hx.trans (List.suffix_cons _ _)⟩

lemma length_cons (c : Step X) (p : Route X) : length (c::p) = c.2.2 + length p := by
  rcases c with ⟨_,_,_⟩
  rfl

lemma Path.mono (h : Path G z p) (incl : ∀ v a, G v a → F v a) : Path F z p := by
  induction h with
  | root => exact .root
  | go hv _ ih => exact .go (incl _ _ hv) ih

lemma Path.from_steps (h : Path G z p) (incl : ∀ v a, (v,a) ∈ p → F v a) : Path F z p := by
  induction h with
  | root => exact .root
  | @go v a p hv _ ih =>
    exact .go (incl v a List.mem_cons_self) (ih (fun x b hx => incl x b (List.mem_cons_of_mem _ hx)))

lemma Path.mem (h : Path G z p) (ha : (v,a) ∈ p) : G v a := by
  induction h with
  | root => exact (List.not_mem_nil ha).elim
  | go hv _ ih =>
    rcases List.mem_cons.mp ha with he|hm
    · cases he
      exact hv
    · exact ih hm

lemma Path.start (h : Path G z []) : z = none := by cases h; rfl

lemma Path.entry (h : Path G z ((v,a)::p)) : z = some v ∧ G v a ∧ Path G a.1 p := by
  cases h with
  | go hv hp => exact ⟨rfl,hv,hp⟩

lemma Path.end_unique (h : Path G z p) {y : Option (Node X)} (h' : Path G y p) : z = y := by
  cases h with
  | root => exact h'.start.symm
  | go _ _ => exact h'.entry.1.symm

lemma Path.suffix (h : Path G z p) (hq : q <:+ p) : ∃ y, Path G y q := by
  obtain ⟨r,rfl⟩ := hq
  induction r generalizing z with
  | nil => exact ⟨z,h⟩
  | cons c r ih =>
    rcases c with ⟨c,a⟩
    exact ih h.entry.2.2

lemma Path.leaf_end (S : Skeleton G) {x : X} (h : Path G (some (.inl x)) p)
    (h' : Path G z q) (hp : p <:+ q) : p = q := by
  rcases suffix_split hp with he|⟨⟨v,par,d⟩,hv⟩
  · exact he
  · obtain ⟨_,ht⟩ := h'.suffix hv
    have hh := ht.entry
    have ep : par = some (.inl x) := hh.2.2.end_unique h
    subst par
    obtain ⟨_,a⟩ := S.leaf hh.2.1
    cases a

lemma Path.dist (S : Skeleton G) (h : Path G z p) (hq : q <:+ p) :
    length q ≤ length p := by
  obtain ⟨r,rfl⟩ := hq
  induction r generalizing z with
  | nil => exact le_rfl
  | cons c r ih =>
    rcases c with ⟨v,a⟩
    have he := h.entry
    rw [List.cons_append,length_cons]
    exact le_trans (ih he.2.2) (le_add_of_nonneg_left (S.positive he.2.1).le)

lemma Path.dist_rigid (S : Skeleton G) (h : Path G z p) (hq : q <:+ p)
    (he : length p ≤ length q) : q = p := by
  rcases suffix_split hq with h'|⟨⟨v,a⟩,hv⟩
  · exact h'
  obtain ⟨_,ht⟩ := h.suffix hv
  have hle := h.dist S hv
  rw [length_cons] at hle
  exact (not_lt_of_ge he (lt_of_lt_of_le
    (lt_add_of_pos_left _ (S.positive ht.entry.2.1)) hle)).elim

lemma Path.nested (S : Skeleton G) (h : Path G z p) (hq : q <:+ p) (hr : r <:+ p)
    (hl : length q ≤ length r) : q <:+ r := by
  rcases List.suffix_or_suffix_of_suffix hq hr with he|he
  · exact he
  obtain ⟨_,ht⟩ := h.suffix hq
  rw [ht.dist_rigid S he hl]

lemma Path.same_length (S : Skeleton G) (h : Path G z p) (hq : q <:+ p) (hr : r <:+ p)
    (hl : length q = length r) : q = r := by
  obtain ⟨_,ht⟩ := h.suffix hr
  exact ht.dist_rigid S (h.nested S hq hr hl.le) hl.ge

lemma Path.positive (S : Skeleton G) (h : Path G (some v) p) : 0 < length p := by
  have h₀ := h.dist S (bottom_suffix p)
  apply lt_of_le_of_ne h₀
  intro e
  have eq := h.dist_rigid S (bottom_suffix p) e.ge
  rw [← eq] at h
  cases h

lemma Path.levels (S : Skeleton G) (h : Path G (some v) p) (hu : (u,a) ∈ p) :
    u = v ∨ S.level v < S.level u := by
  suffices hn : ∀ {y r}, Path G y r → (u,a) ∈ r →
      ∀ w, y = some w → u = w ∨ S.level w < S.level u from hn h hu v rfl
  intro y r hr
  induction hr with
  | root => intro _ w he; cases he
  | @go x b r hb hr ih =>
    intro hm w he
    cases he
    rcases List.mem_cons.mp hm with he|ht
    · cases he
      exact Or.inl rfl
    rcases b with ⟨_|v,d⟩
    · cases hr; cases ht
    · have hd := S.down hb
      rcases ih ht v rfl with he|hl
      · exact Or.inr (he ▸ hd)
      · exact Or.inr (hd.trans hl)

lemma Path.strict (S : Skeleton G) (h : Path G a.1 p) (ha : G v a) (hu : (u,b) ∈ p) :
    S.level v < S.level u := by
  rcases a with ⟨_|x,d⟩
  · cases h; cases hu
  · rcases h.levels S hu with he|hl
    · rw [he]; exact S.down ha
    · exact (S.down ha).trans hl

lemma Compatible.symm (h : Compatible p q) : Compatible q p :=
  fun v a b ha hb => (h v b a hb ha).symm

lemma Path.compatible (S : Skeleton G) (h : Path G z p) : Compatible p p := by
  induction h with
  | root => intro _ _ _ ha; cases ha
  | @go v a p hv hp ih =>
    intro x b c hb hc
    rcases List.mem_cons.mp hb with eb|hb <;> rcases List.mem_cons.mp hc with ec|hc
    · cases eb; cases ec; rfl
    · cases eb; exact (lt_irrefl _ (hp.strict S hv hc)).elim
    · cases ec; exact (lt_irrefl _ (hp.strict S hv hb)).elim
    · exact ih _ _ _ hb hc

lemma Realizes.unique {p : Route X} (h : Realizes G i p) (h' : Realizes G j p) : i = j := by
  have he := h.1.end_unique h'.1
  exact Prod.ext (Sum.inl.inj (Option.some.inj he)) (h.2.symm.trans h'.2)

lemma Common.trans (a : Common p q d) (b : Common q r d) : Common p r d := by
  obtain ⟨u,hp,hq,hu⟩ := a
  obtain ⟨v,hq',hr,hv⟩ := b
  rcases List.suffix_or_suffix_of_suffix hq hq' with e|e
  · exact ⟨u,hp,e.trans hr,hu⟩
  · exact ⟨v,e.trans hp,hr,hv⟩

end Network

end OrderedDisplays
