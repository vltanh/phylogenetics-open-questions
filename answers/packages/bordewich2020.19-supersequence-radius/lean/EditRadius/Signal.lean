module

public import EditRadius.Ties
public import EditRadius.Densities

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem across {A I : Type} [Fintype A] [Fintype I]
    (T : I → Word) (X : Word) (w : A → ℕ) (Z : A → Word)
    (opt : ∀ Y, ∑ i, lev (T i) X ≤ ∑ i, lev (T i) Y) :
    (∑ i, mass w * lev (T i) X) ≤ ∑ i, bill w (fun e => lev (T i) (Z e)) := by
  unfold mass bill
  simp only [sum_mul]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun i e => w e * lev (T i) (Z e))]
  exact sum_le_sum fun e _ => by rw [←mul_sum,←mul_sum]; exact Nat.mul_le_mul_left _ (opt (Z e))

private theorem price_gap {A : Type} [Nonempty A] (Z : A → Word) (g : A → ℕ)
    (X T : Word) (C : ℕ) (hg : ∀ c, g c ≤ C)
    (placement : ∀ c, lev X (Z c) ≤ g c) :
    upperCost Z g T ≤ lev T X + 2*C := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have tri := lev_triangle T X (Z a)
  refine le_trans (b:=lev T (Z a) + g a) (Nat.sInf_le
    (s:=Set.range (fun c => lev T (Z c) + g c)) ⟨a,rfl⟩) ?_
  have := hg a
  have := placement a
  omega

/-- **Lemma 31** (`lem:pivot`). A nonempty list of strict rows contains a frequent correct start under the clean row bound. -/
theorem median_pivot {A I K : Type} [Fintype A] [Nonempty A] [Fintype I]
    [DecidableEq K] (Z : A → Word) (d : A → A → ℕ)
    (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T : I → Word) (X : Word) (placement : ∀ c, lev X (Z c) ≤ g c)
    (opt : ∀ Y, ∑ i, lev (T i) X ≤ ∑ i, lev (T i) Y)
    (C Q r : ℕ) (hg : ∀ c, g c ≤ C) (hw : mass w ≤ Q)
    (keys : I → Finset K) (parts : Finset K) (size : parts.card ≤ r)
    (exactAway : ∀ i, Disjoint parts (keys i) → upperCost Z g (T i) ≤ lev (T i) X)
    (hn : (activeRows Z g w T).Nonempty) :
    ∃ a ∈ parts,
      (activeRows Z g w T).card ≤
        2*C*Q*r*((activeRows Z g w T).filter fun i => a ∈ keys i).card := by
  classical
  let S := activeRows Z g w T
  let M := fun i => bill w (fun e => lev (T i) (Z e))
  let B := fun i => upperCost Z g (T i)
  let n := fun i => ∑ a ∈ parts, if i ∈ S ∧ a ∈ keys i then 1 else 0
  have mem (i : I) : i ∈ S ↔ M i < mass w * B i := by
    simp [S,M,B,activeRows]
  have step (i : I) :
      M i + (if i ∈ S then 1 else 0) ≤ mass w * lev (T i) X + 2*C*Q*n i := by
    obtain ⟨small,mi,tie⟩ := same_cost Z d g w law near (T i) X placement
    change lev (T i) X ≤ B i at small
    change M i ≤ mass w * B i at mi
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      have h := (mem i).mp hi
      have nearCosts : M i + 1 ≤ mass w * B i := h
      by_cases hd : Disjoint parts (keys i)
      · have exact := Nat.mul_le_mul_left (mass w) (exactAway i hd)
        change mass w * B i ≤ _ at exact
        omega
      obtain ⟨a,ha,hk⟩ := not_disjoint_iff.mp hd
      have one : 1 ≤ n i := by
        dsimp [n]
        rw [←card_filter]
        exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hi,hk⟩⟩
      have bound : B i ≤ lev (T i) X + 2*C := price_gap Z g X (T i) C hg placement
      have h1 : mass w * B i ≤ mass w * lev (T i) X + 2*C*Q*n i := by
        rw [mul_comm (mass w) (B i)]
        calc
          _ ≤ (lev (T i) X + 2*C) * mass w := Nat.mul_le_mul_right _ bound
          _ = mass w * lev (T i) X + 2*C*mass w := by ring
          _ ≤ _ := Nat.add_le_add_left (by
            have this := Nat.mul_le_mul_left (2*C) hw
            have more := Nat.mul_le_mul_right (2*C*Q) one
            nlinarith) _
      exact nearCosts.trans h1
    · rw [ite_eq_right hi]
      have rev := not_lt.mp (mt (mem i).mpr hi)
      have eq : lev (T i) X = B i := tie (le_antisymm mi rev)
      rw [eq]
      omega
  have total := sum_le_sum (s:=univ) fun i _ => step i
  rw [sum_add_distrib,sum_add_distrib,←mul_sum (a:=2*C*Q),←card_filter,
    show univ.filter (fun i => i ∈ S) = S by ext; simp] at total
  let mult := fun a => (S.filter fun i => a ∈ keys i).card
  have inc : (∑ i, n i) = ∑ a ∈ parts, mult a := by
    unfold n mult
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [←card_filter]
    congr 1
    ext i
    simp
  rw [inc] at total
  have opt' : (∑ i, mass w * lev (T i) X) ≤ ∑ i, M i := across T X w Z opt
  have bound : S.card ≤ 2*C*Q*(∑ a ∈ parts, mult a) := by omega
  have hp : parts.Nonempty := by
    by_contra! h
    simp [h] at bound
    exact hn.ne_empty bound
  obtain ⟨a,ha,hmax⟩ := exists_mem_eq_sup' hp mult
  have h : (∑ b ∈ parts, mult b) ≤ r*mult a := by
    refine le_trans (sum_le_sum (g:=fun _ => mult a) ?_) ?_
    · intro b hb
      rw [←hmax]
      exact le_sup' mult hb
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size
  refine ⟨a,ha,?_⟩
  change S.card ≤ 2*C*Q*r*mult a
  rw [mul_assoc (2*C*Q)]
  exact bound.trans (Nat.mul_le_mul_left _ h)

/-- **Lemma 31** (`lem:pivot`). Without strict rows all admissible placements have the same distances. -/
theorem no_signal {A I : Type} [Fintype A] [Nonempty A] [Fintype I]
    (Z : A → Word) (d : A → A → ℕ)
    (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T : I → Word) (he : activeRows Z g w T = ∅) (X Y : Word)
    (px : ∀ c, lev X (Z c) ≤ g c) (py : ∀ c, lev Y (Z c) ≤ g c) :
    ∀ i, lev (T i) X = lev (T i) Y := by
  intro i
  have h : bill w (fun e => lev (T i) (Z e)) = mass w * upperCost Z g (T i) := by
    refine le_antisymm (same_cost Z d g w law near (T i) X px).2.1 ?_
    by_contra! lt
    exact (show i ∉ activeRows Z g w T by simp [he]) (mem_filter.mpr ⟨mem_univ _,lt⟩)
  exact ((same_cost Z d g w law near (T i) X px).2.2 h).trans
    ((same_cost Z d g w law near (T i) Y py).2.2 h).symm

end EditRadius
