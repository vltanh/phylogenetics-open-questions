module

public import MarkedSplits.Rank
public import MarkedSplits.Ordering

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P : Profile} {H : Coloured}
  {A B : Finset Arc} {a b c u v w : V} {e : Arc}

theorem compact.root_mem (h : compact P H) : H.G.root ∈ H.G.vertices := h.1

theorem compact.not_tip (h : compact P H) : H.G.root ∉ tips P.taxa := h.2.1

theorem compact.tip_mem (h : compact P H) : tips P.taxa ⊆ H.G.vertices := h.2.2.1

theorem compact.ends (h : compact P H) (e : Arc) (he : e ∈ H.G.arcs) :
    e.1 ∈ H.G.vertices ∧ e.2 ∈ H.G.vertices := h.2.2.2.1 e he

theorem compact.acyclic (h : compact P H) :
    ∃ t : V → ℕ, ∀ e ∈ H.G.arcs, t e.1 < t e.2 := h.2.2.2.2.1

theorem compact.degree (h : compact P H) {v : V} (hv : v ∈ H.G.vertices) :
    (if v = H.G.root then (pre H.G.arcs v).card = 0 else 1 ≤ (pre H.G.arcs v).card) ∧
    (post H.G.arcs v).card = (if v = H.G.root then 1 else
      if v ∈ tips P.taxa then 0 else 2) := h.2.2.2.2.2.1 v hv

theorem compact.used (h : compact P H) (he : e ∈ H.G.arcs) :
    ∃ i, e ∈ H.paths i := h.2.2.2.2.2.2.1 e he

theorem compact.sub (h : compact P H) (i : Fin 4) : H.paths i ⊆ H.G.arcs :=
  (h.2.2.2.2.2.2.2 i).1

theorem compact.root_tip (h : compact P H) (i : Fin 4) {x : ℕ} (hx : x ∈ P.taxa) :
    reaches (H.paths i) H.G.root (.inl x) := (h.2.2.2.2.2.2.2 i).2.1 x hx

theorem compact.image (h : compact P H) (i : Fin 4) (he : e ∈ H.paths i) :
    (pre (H.paths i) e.2).card = 1 ∧ reaches (H.paths i) H.G.root e.1 ∧
    ∃ x ∈ P.taxa, reaches (H.paths i) e.2 (.inl x) :=
  (h.2.2.2.2.2.2.2 i).2.2.1 e he

theorem compact.row (h : compact P H) (i : Fin 4) :
    clades H.G (H.paths i) P.taxa = P.rows i := (h.2.2.2.2.2.2.2 i).2.2.2

@[simp] theorem mem_pre : a ∈ pre A b ↔ (a,b) ∈ A := by
  constructor
  · rintro ha
    obtain ⟨⟨x,y⟩, he, rfl⟩ := mem_image.mp ha
    obtain ⟨hm, rfl⟩ := mem_filter.mp he
    exact hm
  · exact fun he => mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨he,rfl⟩, rfl⟩

@[simp] theorem mem_post : b ∈ post A a ↔ (a,b) ∈ A := by
  constructor
  · rintro ha
    obtain ⟨⟨x,y⟩, he, rfl⟩ := mem_image.mp ha
    obtain ⟨hm, rfl⟩ := mem_filter.mp he
    exact hm
  · exact fun he => mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨he,rfl⟩, rfl⟩

theorem pre_mono (h : A ⊆ B) (v : V) : pre A v ⊆ pre B v :=
  fun _ hu => mem_pre.mpr (h (mem_pre.mp hu))

theorem post_mono (h : A ⊆ B) (v : V) : post A v ⊆ post B v :=
  fun _ hu => mem_post.mpr (h (mem_post.mp hu))

theorem reaches.mono (ha : reaches A a b) (h : A ⊆ B) : reaches B a b := by
  induction ha with
  | refl => exact .refl
  | tail _ he ih => exact Relation.ReflTransGen.tail ih (h he)

theorem reaches.incoming (ha : reaches A a b) (hb : b ≠ a) :
    ∃ v, reaches A a v ∧ (v,b) ∈ A :=
  (Relation.ReflTransGen.cases_tail ha).resolve_left hb

theorem reaches.trans (ha : reaches A a b) (hb : reaches A b c) : reaches A a c :=
  Relation.ReflTransGen.trans ha hb

theorem reaches.tail (ha : reaches A a b) (he : (b,c) ∈ A) : reaches A a c :=
  Relation.ReflTransGen.tail ha he

theorem reaches.head (ha : reaches A b c) (he : (a,b) ∈ A) : reaches A a c :=
  Relation.ReflTransGen.head he ha

theorem reaches.le (ha : reaches A a b) {t : V → ℕ} (ht : ∀ e ∈ A, t e.1 < t e.2) :
    t a ≤ t b := by
  induction ha with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (ht _ he).le

theorem compact.root_empty (h : compact P H) : (pre H.G.arcs H.G.root).card = 0 := by
  simpa using (h.degree h.root_mem).1

theorem compact.no_root (h : compact P H) (he : (u,v) ∈ H.G.arcs) : v ≠ H.G.root := by
  rintro rfl
  have hp := card_pos.mpr ⟨u, mem_pre.mpr he⟩
  exact (Nat.ne_of_gt hp) h.root_empty

theorem compact.in_image (h : compact P H) (i : Fin 4) (ha : reaches (H.paths i) H.G.root v)
    (hv : v ≠ H.G.root) : (pre (H.paths i) v).card = 1 := by
  obtain ⟨u, _, he⟩ := ha.incoming hv
  exact (h.image i he).1

theorem compact.single (h : compact P H) (i : Fin 4) :
    ∀ v, (pre (H.paths i) v).card ≤ 1 := by
  intro v
  by_cases hz : (pre (H.paths i) v).card = 0
  · omega
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  exact (h.image i (mem_pre.mp hu)).1.le

theorem successor_count (A : Finset Arc) (v : V) :
    (post A v).card = (A.filter fun e => e.1 = v).card := by
  unfold post
  apply card_image_of_injOn
  intro x hx y hy hs
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hs

theorem sum_post {S : Finset V} (h : ∀ e ∈ A, e.1 ∈ S) :
    ∑ v ∈ S, (post A v).card = A.card := by
  simp_rw [successor_count]
  exact (card_eq_sum_card_fiberwise (f := Prod.fst) h).symm

theorem sum_pre {S : Finset V} (h : ∀ e ∈ A, e.2 ∈ S) :
    ∑ v ∈ S, (pre A v).card = A.card := by
  simp_rw [predecessor_count]
  exact (card_eq_sum_card_fiberwise (f := Prod.snd) h).symm

theorem count_indicator {S T : Finset V} (h : S ⊆ T) :
    (∑ v ∈ T, if v ∈ S then 1 else 0 : ℕ) = S.card := by
  have h' : T.filter (· ∈ S) = S := by ext v; simp only [mem_filter]; exact and_iff_right_of_imp (fun hu => h hu)
  rw [← sum_filter, h']
  simp

theorem missing_forks_bound {P : Profile} {H : Coloured} (hc : compact P H)
    (S : Finset V) (i : Fin 4) (hsub : S ⊆ H.G.vertices)
    (hmiss : ∀ v ∈ S, (post H.G.arcs v).card = 2 ∧ (post (H.paths i) v).card < 2) :
    S.card ≤ rank H.G := by
  let G := H.G
  let A := H.paths i
  have bound (v : V) (hv : v ∈ G.vertices) :
      (if v ∈ S then 1 else 0) + 1 + (post A v).card ≤
      (post G.arcs v).card + (if v ∈ ({G.root} : Finset V) then 1 else 0) +
        (pre A v).card := by
    have hd : (post G.arcs v).card = (if v = G.root then 1 else
        if v ∈ tips P.taxa then 0 else 2) := (hc.degree hv).2
    have hdeg := card_le_card (post_mono (hc.sub i) v)
    change (post A v).card ≤ (post G.arcs v).card at hdeg
    simp only [mem_singleton]
    by_cases hr : v = G.root
    · have hh : v ∉ S := by
        intro h
        have htwo : (post G.arcs v).card = 2 := (hmiss v h).1
        rw [ite_eq_left hr] at hd
        omega
      rw [ite_eq_left hr] at hd
      rw [ite_eq_left hr, ite_eq_right hh]
      omega
    rw [ite_eq_right hr] at hd ⊢
    by_cases hl : v ∈ tips P.taxa
    · have hh : v ∉ S := by
        intro h
        have htwo : (post G.arcs v).card = 2 := (hmiss v h).1
        rw [ite_eq_left hl] at hd
        omega
      rw [ite_eq_right hh]
      obtain ⟨x,hx, rfl⟩ := mem_image.mp hl
      have hpre : (pre A (.inl x)).card = 1 := hc.in_image i (hc.root_tip i hx) hr
      omega
    rw [ite_eq_right hl] at hd
    have hpre : 0 < (post A v).card → (pre A v).card = 1 := by
      intro ha
      obtain ⟨u,hu⟩ := card_pos.mp ha
      exact hc.in_image i (hc.image i (mem_post.mp hu)).2.1 hr
    by_cases hh : v ∈ S
    · rw [ite_eq_left hh]
      have : (post A v).card < 2 := (hmiss v hh).2
      omega
    rw [ite_eq_right hh]
    omega
  have hh : S ⊆ G.vertices := hsub
  have hr : ({G.root} : Finset V) ⊆ G.vertices := singleton_subset_iff.mpr hc.root_mem
  have hsum := sum_le_sum bound
  have h₁ : ∑ v ∈ G.vertices, (post G.arcs v).card = G.arcs.card :=
    sum_post fun e he => (hc.ends e he).1
  have h₂ : ∑ v ∈ G.vertices, (post A v).card = A.card :=
    sum_post fun e he => (hc.ends e (hc.sub i he)).1
  have h₃ : ∑ v ∈ G.vertices, (pre A v).card = A.card :=
    sum_pre fun e he => (hc.ends e (hc.sub i he)).2
  simp only [sum_add_distrib, count_indicator hh, count_indicator hr, h₁, h₂, h₃,
    card_singleton] at hsum
  have hunit : (∑ _ ∈ G.vertices, (1 : ℕ)) = G.vertices.card := by simp
  change S.card ≤ (G.arcs.card+1)-G.vertices.card
  omega

theorem hidden_bound {P : Profile} {H : Coloured} (hc : compact P H) :
    (hidden H).card ≤ rank H.G := by
  exact missing_forks_bound hc _ 0 (filter_subset _ _) fun _ h =>
    ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2 0⟩

theorem hidden_cap {P : Profile} {H : Coloured} (_hp : good P) (hc : compact P H) :
    (hidden H).card ≤ 2 * rank H.G := by
  have := hidden_bound hc
  omega

end MarkedSplits
