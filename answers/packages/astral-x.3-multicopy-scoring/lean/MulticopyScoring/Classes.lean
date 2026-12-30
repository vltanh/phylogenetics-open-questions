module

public import MulticopyScoring.Events

@[expose] public section

noncomputable section
open Finset MulticopyScoringDraft

namespace MulticopyScoring

variable {S : Type*} [DecidableEq S]

/-- `prop:classes` Each slot selection contains four distinct species. -/
theorem class_distinct (A B C : Finset S) (c : Paint S)
    (J : Finset MulticopyScoringDraft.Task) (hJ : J ⊆ Assignments)
    (p : MulticopyScoringDraft.Task) (U : Finset S) (b d : S)
    (h : (⟨p,U,b,d⟩ : Σ _ : MulticopyScoringDraft.Task, Finset S × S × S) ∈
      selected A B C c J) : (insert b (insert d U)).card = 4 := by
  obtain ⟨hp,hh⟩ := mem_sigma.mp h
  obtain ⟨_,h1,h2,h3⟩ := mem_filter.mp (hJ hp)
  obtain ⟨⟨hu,hc⟩,⟨_,hb⟩,_,hd⟩ := (show (U ⊆ colors A c p.1 ∧ U.card = 2) ∧
      (b ∈ B ∧ c b = p.2.1) ∧ (d ∈ C ∧ c d = p.2.2) from by
        simpa only [slots, colors, mem_product, mem_powersetCard, mem_filter] using hh)
  have hx (x : S) (h : x ∈ U) : c x = p.1 := (mem_filter.mp (hu h)).2
  have nb : b ∉ U := fun h => h1 ((hx b h).symm.trans hb)
  have nd : d ∉ U := fun h => h2 ((hx d h).symm.trans hd)
  have hd' : b ≠ d := fun he => h3 (hb.symm.trans ((congrArg c he).trans hd))
  rw [card_insert_of_notMem (by simp [hd', nb]), card_insert_of_notMem nd, hc]

/-- `prop:classes` Count the balanced and unbalanced selections by products. -/
theorem local_classes (A B C : Finset S) (c : Paint S) :
    classes A B C c = LocalWeight (ColorCount A c) (ColorCount B c) (ColorCount C c) := by
  simp only [classes, selected, slots, colors, card_sigma, card_product, card_powersetCard,
    LocalWeight, ColorCount, Nat.add_mul, sum_add_distrib, mul_assoc]

/-- `lem:outside` An updated exterior remains disjoint from the child species. -/
theorem exterior_safe (flag : Bool) (E A B : Finset S) (hE : Disjoint E (A ∪ B))
    (hs : flag = true → Disjoint A B) : Disjoint (ExteriorUpdate flag E B) A := by
  cases flag with
  | false => exact (disjoint_union_right.mp hE).1
  | true =>
      exact disjoint_union_left.mpr ⟨(disjoint_union_right.mp hE).1, (hs rfl).symm⟩

theorem push_counts (flag : Bool) (c : Paint S) (E B : Finset S) (h : Disjoint E B) :
    push flag (ColorCount E c) (ColorCount B c) = ColorCount (ExteriorUpdate flag E B) c := by
  funext i
  exact (exterior_color_pass _ _ _ _ _ (fun _ => h)).symm

/-- `thm:score` The signed and explicit class scores agree on each valid subtree. -/
theorem batch_exact (t : Family S) (ht : valid t) (c : Paint S)
    (E : Finset S) (hE : Disjoint E (names t)) :
    batch c t (ColorCount E c) = explicitScore c t E := by
  induction t generalizing E with
  | leaf s => rfl
  | node flag l r hl hr =>
      obtain ⟨hL,hR,hS⟩ := ht
      rw [names] at hE
      have hb := exterior_safe flag E _ _ hE hS
      have ha := exterior_safe flag E (names r) (names l) (by rwa [union_comm])
        (fun hs => (hS hs).symm)
      obtain ⟨heL,heR⟩ := disjoint_union_right.mp hE
      rw [batch, explicitScore, inside_exact, inside_exact, push_counts _ _ _ _ heR,
        push_counts _ _ _ _ heL, hl hL _ hb, hr hR _ ha, local_classes]

/-- `thm:score` Summation preserves exactness across the input families. -/
theorem forest_exact (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (c : Paint S) : packedWeight forest c = exactWeight forest c := by
  unfold packedWeight exactWeight
  congr 1
  apply List.map_congr_left
  intro t ht
  have hh : ColorCount ∅ c = 0 := by funext i; simp [ColorCount]
  rw [← hh]
  exact batch_exact _ (hf _ ht) _ _ (by simp)

end MulticopyScoring
