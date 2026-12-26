module
public import CrossingDeletion.Window
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

theorem near.symm (h : near K i j) : near K j i := ⟨h.2,h.1⟩

def shade (a : List ℕ) (s : Word) (D : Finset ℕ) (K : ℕ) :=
  D.biUnion fun x => window a (s.pos.idxOf x) (3*K) (3*K)

def marked (a : List ℕ) (s t : Word) (E : Finset Pair) (K : ℕ) :=
  shade a s (missing s E Prod.fst) K ∪ shade a t (missing t E Prod.snd) K

theorem shade_card (a : List ℕ) (s : Word) (D : Finset ℕ) (K : ℕ) :
    (shade a s D K).card ≤ D.card * (6*K+1) := by
  refine card_biUnion_le.trans ?_
  have h : ∀ x ∈ D, (window a (s.pos.idxOf x) (3*K) (3*K)).card ≤ 6*K+1 :=
    fun _ _ => (window_card _ _ _ _).trans (by omega)
  simpa using sum_le_sum h

theorem Realizes.marked_card (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t)
    (a : List ℕ) : (marked a s t E (ka+kb)).card ≤ quota (ka+kb) := by
  obtain ⟨x,y⟩ := h.lost hs ht
  refine (card_union_le _ _).trans ((Nat.add_le_add (shade_card _ _ _ _) (shade_card _ _ _ _)).trans ?_)
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add x y)

theorem shade_in (hi : i ∈ a) (hj : j ∈ D) (h : near (3*K) (a.idxOf i) (s.pos.idxOf j)) :
    i ∈ shade a s D K :=
  mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨List.mem_toFinset.mpr hi,h⟩⟩

theorem clear (ha : Valid s) (hu : u ∈ s.pos) (hv : v ∈ s.pos)
    (hi : i ∈ a) (hd : D ⊆ s.pos.toFinset) (he : i ∉ shade a s D K)
    (h1 : near (3*K) (a.idxOf i) (s.pos.idxOf u))
    (h2 : near (3*K) (a.idxOf i) (s.pos.idxOf v)) :
    earlier D u = earlier D v := by
  ext j
  simp only [earlier,mem_filter]
  by_cases hj : j ∈ D
  · have hj' := List.mem_toFinset.mp (hd hj)
    have hm : ¬near (3*K) (a.idxOf i) (s.pos.idxOf j) := fun h => he (shade_in hi hj h)
    rw [← rank_lt ha.1 hj' hu,← rank_lt ha.1 hj' hv]
    simp only [hj,true_and]
    unfold near at *
    omega
  simp [hj]

theorem Realizes.constant_shift (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t)
    (hp : p ∈ E) (hq : q ∈ E) (he : p.1 ∉ marked s.pos s t E (ka+kb))
    (hn : near (2*(ka+kb)) (s.pos.idxOf p.1) (s.pos.idxOf q.1)) : steady s t p q := by
  obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr he)
  obtain ⟨px,py⟩ := h.active _ hp
  obtain ⟨qx,qy⟩ := h.active _ hq
  have := h.displacement hs ht hp
  have := h.displacement hs ht hq
  unfold near at hn
  have f := clear hs px qx px sdiff_subset a (by unfold near; omega) (by unfold near; omega)
  have g := clear ht py qy px sdiff_subset b (by unfold near; omega) (by unfold near; omega)
  have u := h.ranks hs ht hp
  have v := h.ranks hs ht hq
  unfold missing at u v
  rw [f,g] at u
  unfold steady
  omega

end CrossingDeletion
