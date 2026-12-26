module
public import CrossingDeletion.Relation
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}


def earlier (D : Finset ℕ) (i : ℕ) := D.filter (· < i)

def missing (s : Word) (E : Finset Pair) (f : Pair → ℕ) : Finset ℕ :=
  s.pos.toFinset \ E.image f

theorem rank_earlier (ha : a.Pairwise (· < ·)) (hi : i ∈ a) :
    a.idxOf i = (earlier a.toFinset i).card := by
  induction a with
  | nil => simp at hi
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.pairwise_cons.mp ha
    rw [List.toFinset_cons]
    by_cases he : x = i
    · subst x
      have eq : earlier (insert i l.toFinset) i = ∅ := by
        ext y
        simp only [earlier,mem_filter,mem_insert,List.mem_toFinset,notMem_empty,iff_false]
        rintro ⟨e|h,hy⟩
        · omega
        exact not_lt_of_ge (hx _ h).le hy
      rw [eq,List.idxOf_cons_self,card_empty]
    have hi := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
    have hxi := hx i hi
    have hn : x ∉ earlier l.toFinset i := fun z =>
      (lt_irrefl _) (hx _ (List.mem_toFinset.mp (mem_filter.mp z).1))
    rw [List.idxOf_cons_ne _ he,ih hl hi]
    unfold earlier at *
    rw [filter_insert,ite_eq_left hxi,card_insert_of_notMem hn]

theorem rank_lt (ha : a.Pairwise (· < ·)) (hi : i ∈ a) (hj : j ∈ a) :
    a.idxOf i < a.idxOf j ↔ i < j := by
  have step {x y} (hx : x ∈ a) (hy : y ∈ a) (hxy : a.idxOf x < a.idxOf y) : x < y := by
    have h := List.pairwise_iff_getElem.mp ha _ _ (List.idxOf_lt_length_iff.mpr hx)
      (List.idxOf_lt_length_iff.mpr hy) hxy
    simpa only [List.getElem_idxOf] using h
  refine ⟨step hi hj,fun h => ?_⟩
  rcases lt_trichotomy (a.idxOf i) (a.idxOf j) with v|v|v
  · exact v
  · exact False.elim (h.ne ((List.idxOf_inj hi).mp v))
  exact False.elim (not_lt_of_ge h.le (step hj hi v))

theorem active_sub {f : Pair → ℕ} (act : ∀ p ∈ E, f p ∈ s.pos) :
    E.image f ⊆ s.pos.toFinset := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact List.mem_toFinset.mpr (act p hp)

theorem missing_card {f : Pair → ℕ} (hs : Valid s) (act : ∀ p ∈ E, f p ∈ s.pos)
    (inj : Set.InjOn f (E : Set Pair)) :
    (missing s E f).card = s.pos.length - E.card := by
  rw [missing,card_sdiff_of_subset (active_sub act),List.toFinset_card_of_nodup hs.nd,
    card_image_of_injOn inj]

theorem rank_sum {f : Pair → ℕ} (hs : Valid s) (act : ∀ p ∈ E, f p ∈ s.pos)
    (inj : Set.InjOn f (E : Set Pair)) (hp : p ∈ E) :
    s.pos.idxOf (f p) = (E.filter fun q => f q < f p).card +
      (earlier (missing s E f) (f p)).card := by
  let T := E.filter fun q => f q < f p
  have U := active_sub act
  have eq : earlier s.pos.toFinset (f p) = T.image f ∪ earlier (missing s E f) (f p) := by
    ext x
    simp only [earlier,T,missing,mem_union,mem_filter,mem_sdiff]
    by_cases h : x ∈ E.image f
    · have a := U h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      simp only [mem_image, mem_filter]
      grind
    simp only [mem_image,mem_filter] at h ⊢
    grind
  have d : Disjoint (T.image f) (earlier (missing s E f) (f p)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (image_mono f (filter_subset _ _) hx)
  rw [rank_earlier hs.1 (act p hp),eq,card_union_of_disjoint d,
    card_image_of_injOn (inj.mono (show (T : Set Pair) ⊆ E from fun _ h => (mem_filter.mp h).1))]

theorem Realizes.ranks (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t)
    (hp : p ∈ E) :
    s.pos.idxOf p.1 + (earlier (missing t E Prod.snd) p.2).card =
      t.pos.idxOf p.2 + (earlier (missing s E Prod.fst) p.1).card := by
  have eq : E.filter (fun q => q.1 < p.1) = E.filter (fun q => q.2 < p.2) :=
    filter_congr fun q hq => h.order q hq p hp
  rw [rank_sum hs (fun q hq => (h.active q hq).1) h.order.first hp,
    rank_sum ht (fun q hq => (h.active q hq).2) h.order.second hp,eq]
  omega

theorem Realizes.lost (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t) :
    (missing s E Prod.fst).card ≤ ka ∧ (missing t E Prod.snd).card ≤ kb := by
  rw [missing_card hs (fun q hq => (h.active q hq).1) h.order.first,
    missing_card ht (fun q hq => (h.active q hq).2) h.order.second]
  have := h.left
  have := h.right
  omega

theorem Realizes.displacement (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t)
    (hp : p ∈ E) :
    s.pos.idxOf p.1 ≤ t.pos.idxOf p.2 + ka ∧ t.pos.idxOf p.2 ≤ s.pos.idxOf p.1 + kb := by
  have e := h.ranks hs ht hp
  have z := h.lost hs ht
  have a := card_filter_le (missing s E Prod.fst) (fun i => i < p.1)
  have b := card_filter_le (missing t E Prod.snd) (fun j => j < p.2)
  unfold earlier at e
  omega

end CrossingDeletion
