module
public import ThresholdCP.Results
public section
open scoped Classical

namespace ThresholdCPChallenge
open ThresholdCP

theorem nested (n H : ℕ) (P : Input n H) (h : ℕ) :
    Equivalence (layers P h) ∧ ∀ i j, layers P (h+1) i j → layers P h i j :=
  ThresholdCP.nested n H P h

theorem sound (n H : ℕ) (P : Input n H) (D : Matrix n) (hf : feasible P D)
    (h : ℕ) (hh : h ≤ H+1) (i j : Fin n) (hij : layers P h i j) :
    h ≤ D i j :=
  ThresholdCP.sound n H P D hf h hh i j hij

theorem feasibility (n H : ℕ) (P : Input n H) :
    accepted P ↔ ∃ D : Matrix n, feasible P D :=
  ThresholdCP.feasibility n H P

theorem least (n H : ℕ) (P : Input n H) (ha : accepted P) :
    feasible P (depth P) ∧ ∀ D : Matrix n, feasible P D → ∀ i j, depth P i j ≤ D i j :=
  ThresholdCP.least n H P ha

theorem move_bound (n k : ℕ) (size : ℕ → ℕ) (hstart : 1 ≤ size 0)
    (hd : ∀ j < k, 2 * size j ≤ size (j+1)) (hend : size k ≤ n) :
    2^k ≤ n :=
  ThresholdCP.move_bound n k size hstart hd hend

end ThresholdCPChallenge
