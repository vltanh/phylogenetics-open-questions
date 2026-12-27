module
public import AlignmentMargins.Quota

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

namespace Block

variable {n q m : ℕ}

def pattern (A B x : Fin q) (σ : Fin n → Bool) : Fin (n+1) → Fin q :=
  Fin.cases x (fun i => if σ i then A else B)

def rowsAt (rows : Fin (n+1) → Fin (2*m) → Fin q) (k : Fin (2*m)) : Fin (n+1) → Fin q :=
  fun i => rows i k

def occurrences (A B : Fin q) (rows : Fin (n+1) → Fin (2*m) → Fin q) (σ : Fin n → Bool) :
    Finset (Fin m) :=
  univ.filter fun b => rowsAt rows (firstPos b) = pattern A B A σ ∧
    rowsAt rows (secondPos b) = pattern A B B σ

def select (A B : Fin q) (rows : Fin (n+1) → Fin (2*m) → Fin q)
    (k : (Fin n → Bool) → ℕ) (σ : Fin n → Bool) :=
  (((occurrences A B rows σ).sort).take (k σ)).toFinset

def chosen (A B : Fin q) (rows : Fin (n+1) → Fin (2*m) → Fin q)
    (k : (Fin n → Bool) → ℕ) : Finset (Fin m) :=
  univ.biUnion (select A B rows k)

def ample (A B : Fin q) (rows : Fin (n+1) → Fin (2*m) → Fin q)
    (k : (Fin n → Bool) → ℕ) : Prop :=
  ∀ σ, k σ ≤ (occurrences A B rows σ).card

lemma pattern_inj {A B x : Fin q} (h : A ≠ B) :
    Function.Injective (pattern (n := n) A B x) := by
  intro σ τ he
  funext i
  have ht := congrFun he i.succ
  simp only [pattern,Fin.cases_succ] at ht
  cases h₁ : σ i <;> cases h₂ : τ i <;> simp_all [h.symm]

lemma select_in {A B : Fin q} {rows : Fin (n+1) → Fin (2*m) → Fin q}
    {k : (Fin n → Bool) → ℕ} {σ : Fin n → Bool} {b : Fin m}
    (h : b ∈ select A B rows k σ) :
    rowsAt rows (firstPos b) = pattern A B A σ ∧
    rowsAt rows (secondPos b) = pattern A B B σ := by
  have ht := List.mem_of_mem_take (List.mem_toFinset.mp h)
  exact (mem_filter.mp ((mem_sort _).mp ht)).2

lemma select_disjoint {A B : Fin q} (hAB : A ≠ B) (rows : Fin (n+1) → Fin (2*m) → Fin q)
    (k : (Fin n → Bool) → ℕ) :
    (↑(univ : Finset (Fin n → Bool)) : Set _).PairwiseDisjoint (select A B rows k) := by
  intro σ _ τ _ h
  apply disjoint_left.mpr
  intro b hb hb'
  exact h (pattern_inj hAB ((select_in hb).1.symm.trans (select_in hb').1))

lemma select_card {A B : Fin q} {rows : Fin (n+1) → Fin (2*m) → Fin q}
    {k : (Fin n → Bool) → ℕ} (h : ample A B rows k) (σ : Fin n → Bool) :
    (select A B rows k σ).card = k σ := by
  unfold select
  rw [List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)),
    List.length_take,length_sort,min_eq_left (h σ)]

lemma chosen_card {A B : Fin q} (hAB : A ≠ B) {rows : Fin (n+1) → Fin (2*m) → Fin q}
    {k : (Fin n → Bool) → ℕ} (h : ample A B rows k) :
    (chosen A B rows k).card = ∑ σ, k σ := by
  rw [chosen,card_biUnion (select_disjoint hAB _ _)]
  exact sum_congr rfl (fun σ _ => select_card h σ)

lemma occurrences_eq (A B : Fin q) (stream : ℕ → Fin (n+1) → Fin q)
    (σ : Fin n → Bool) (m : ℕ) :
    ((occurrences A B (toRows stream (2*m)) σ).card : ℝ)/m =
      frequency stream (pattern A B A σ) (pattern A B B σ) m := by
  unfold frequency occurrences
  congr 2
  apply card_bij (fun b _ => b.val)
  · intro b hb
    exact mem_filter.mpr ⟨mem_range.mpr b.isLt,(mem_filter.mp hb).2⟩
  · intro a _ b _ h
    exact Fin.ext h
  intro b hb
  have hm := mem_filter.mp hb
  refine ⟨⟨b,mem_range.mp hm.1⟩,mem_filter.mpr ⟨mem_univ _,hm.2⟩,rfl⟩

end Block
end AlignmentMarginsProof
