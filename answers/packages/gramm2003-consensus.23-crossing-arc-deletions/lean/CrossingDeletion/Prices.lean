module
public import CrossingDeletion.Model
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {f g : ℕ → Option ℕ} {X Y : Finset ℕ}

open Sum

theorem prices (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t)
    (a : Point → Label) :
    limits ka kb ((network s t (ka+kb) hs ht).bill (points s t) a) ↔
      (gaps s (choiceAt (a ∘ inl))).card ≤ ka ∧ (gaps t (choiceAt (a ∘ inr))).card ≤ kb ∧
      (paid s (a ∘ inl)).card ≤ quota (ka+kb) ∧ (paid t (a ∘ inr)).card ≤ quota (ka+kb) := by
  simp [limits,Net.bill,network,points,sum_disjSum,expense,choiceAt,gaps,paid]
  rfl

theorem charges (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t)
    (a : Point → Label)
    (ha : limits ka kb ((network s t (ka+kb) hs ht).bill (points s t) a)) :
    ((network s t (ka+kb) hs ht).exceptional (points s t) a).card ≤ 2*quota (ka+kb) := by
  have e : (network s t (ka+kb) hs ht).exceptional (points s t) a =
      (paid s (a ∘ inl)).disjSum (paid t (a ∘ inr)) := by
    ext x
    cases x <;> simp [Net.exceptional,network,points,paid]
  rw [e,card_disjSum]
  have z := (prices _ _ _ _ hs ht a).mp ha
  omega

theorem palette_iff {a : Label} :
    a ∈ palette s t K i ↔ (a.1 = none → a.2 = true) ∧
      ∀ u, a.1 = some u → candidate s t K i u := by
  rcases a with ⟨_|u,_|_⟩ <;> simp [palette]
  all_goals rw [options,mem_filter,List.mem_toFinset]; exact and_iff_right_of_imp And.left

theorem paid_iff {a : ℕ → Label} (hi : i ∈ s.pos) :
    i ∉ paid s a ↔ (a i).2 = false := by simp [paid,hi]

theorem to_side {a : ℕ → Label}
    (cost : (gaps s (choiceAt a)).card ≤ ka) (mark : (paid s a).card ≤ quota K)
    (dom : ∀ i ∈ s.pos, a i ∈ palette s t K i)
    (rel : ∀ i ∈ s.pos, ∀ j ∈ s.pos, linked s K i j → along s t K i j (a i) (a j)) :
    Side s t K ka (choiceAt a) (paid s a) := by
  refine ⟨cost,mark,?_,fun i hi => (palette_iff.mp (dom i hi)).2,?_⟩
  · intro i hi
    obtain ⟨m,n⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨m,(palette_iff.mp (dom _ (List.mem_toFinset.mp m))).1 n⟩
  intro i hi j hj l u v x y
  rw [paid_iff hi,paid_iff hj]
  exact rel _ hi _ hj l u v x y

theorem Side.decorate (h : Side s t K ka f X) :
    (paid s (decorated s f X)).card ≤ quota K ∧
    (∀ i ∈ s.pos, decorated s f X i ∈ palette s t K i) ∧
    (∀ i ∈ s.pos, ∀ j ∈ s.pos, linked s K i j →
      along s t K i j (decorated s f X i) (decorated s f X j)) := by
  refine ⟨(card_le_card ?_).trans h.few,?_,?_⟩
  · intro i hi
    exact (of_decide_eq_true (mem_filter.mp hi).2).2
  · intro i hi
    exact palette_iff.mpr ⟨fun e => decide_eq_true ⟨hi,h.charged
      (mem_filter.mpr ⟨List.mem_toFinset.mpr hi,e⟩)⟩,h.labels i hi⟩
  intro i hi j hj l u v x y
  simpa [decorated,hi,hj] using h.edges _ hi _ hj l u v x y

end CrossingDeletion
