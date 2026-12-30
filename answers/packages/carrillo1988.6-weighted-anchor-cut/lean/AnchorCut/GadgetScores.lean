module
public import AnchorCut.RawScores
@[expose] public section
noncomputable section
namespace AnchorCut

lemma unit_pair_canonical (x : R → Fin 3) (f : R → Fin 3) (u v : R) :
    pairRaw x (canonical f) u v unitD =
      if f u = f v then (if x u = x v then 0 else 1) else 2 := by
  classical
  rw [pairRaw_eq _ _ _ _ _ (by simp [unitD])]
  by_cases hf : f u = f v <;> by_cases hx : x u = x v <;>
    simp [canonical,unitD,hf,hx] <;> norm_num

lemma unit_anchor_canonical (x : R → Fin 3) (f : R → Fin 3) (i : R) :
    anchorRaw id x (canonical f) i unitD = 2 + if f i = x i then 0 else 1 := by
  classical
  rw [anchorRaw_canonical _ _ _ _ _ (by simp [unitD])]
  simp [unitD]
  ring

lemma pin_real_formula (i y z : Fin 3) :
    (2 + (if y = i then 0 else 1) : ℝ) +
      (if y = z then (if (0 : Fin 3) = i then 0 else 1) else 2) = (pin i y z : ℝ) := by
  fin_cases i <;> fin_cases y <;> fin_cases z <;> norm_num [pin]

lemma sum_get (G : Graph n) (h : (Fin n × Fin n) → ℝ) :
    (∑ j : Fin G.length, h (G.get j)) = (G.map h).sum := by
  calc
    (∑ j : Fin G.length, h (G.get j)) = (List.ofFn (h ∘ G.get)).sum := List.sum_ofFn.symm
    _ = (List.map h (List.ofFn G.get)).sum := by rw [List.map_ofFn]
    _ = (G.map h).sum := by rw [List.ofFn_get]

lemma cut_sum (G : Graph n) (f : Fin n → Fin 3) :
    (∑ j : Fin G.length, (if f (G.get j).1 = f (G.get j).2 then (0 : ℝ) else 1)) =
      (cut G f : ℝ) := by
  rw [sum_get G (fun e => if f e.1 = f e.2 then (0 : ℝ) else 1)]
  induction G with
  | nil => simp [cut]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    by_cases h : f u = f v <;> simp [cut,h] at ih ⊢ <;> linarith

lemma hard_edge_eq (G : Graph n) (T : Fin 3 → Fin n) (l : HardRow G T → Fin 3)
    (j : Fin G.length) :
    pairRaw (hardLetter G T) (canonical l) (.inl (G.get j).1) (.inr (.inl j)) unitD +
      pairRaw (hardLetter G T) (canonical l) (.inl (G.get j).2) (.inr (.inl j)) unitD =
    ((2 * (if l (.inl (G.get j).1) = l (.inr (.inl j)) then 0 else 1) +
      2 * (if l (.inl (G.get j).2) = l (.inr (.inl j)) then 0 else 1) : Nat) : ℝ) := by
  rw [unit_pair_canonical,unit_pair_canonical]
  simp only [hardLetter]
  split_ifs <;> norm_num

lemma hard_pin_eq (G : Graph n) (T : Fin 3 → Fin n) (l : HardRow G T → Fin 3)
    (a : Copies G T) :
    anchorRaw id (hardLetter G T) (canonical l) (.inr (.inr a)) unitD +
      pairRaw (hardLetter G T) (canonical l) (.inl (T a.1)) (.inr (.inr a)) unitD =
      (pin a.1 (l (.inr (.inr a))) (l (.inl (T a.1))) : ℝ) := by
  rw [unit_anchor_canonical,unit_pair_canonical]
  simpa [hardLetter,eq_comm] using
    pin_real_formula a.1 (l (.inr (.inr a))) (l (.inl (T a.1)))

lemma hardScore_eq (G : Graph n) (T : Fin 3 → Fin n) (l : HardRow G T → Fin 3) :
    hardScore G T (canonical l) =
      (∑ j : Fin G.length, ((2 * (if l (.inl (G.get j).1) = l (.inr (.inl j)) then 0 else 1) +
        2 * (if l (.inl (G.get j).2) = l (.inr (.inl j)) then 0 else 1) : Nat) : ℝ)) +
      ∑ a : Copies G T, (pin a.1 (l (.inr (.inr a))) (l (.inl (T a.1))) : ℝ) := by
  unfold hardScore
  simp only [hard_edge_eq,hard_pin_eq]

def gadgetCost (G : Graph n) (T : Fin 3 → Fin n) (l : HardRow G T → Fin 3) : Nat :=
  (∑ j : Fin G.length, (2 * (if l (.inl (G.get j).1) = l (.inr (.inl j)) then 0 else 1) +
    2 * (if l (.inl (G.get j).2) = l (.inr (.inl j)) then 0 else 1))) +
  ∑ a : Copies G T, pin a.1 (l (.inr (.inr a))) (l (.inl (T a.1)))

lemma hardScore_cast (G : Graph n) (T : Fin 3 → Fin n) (l : HardRow G T → Fin 3) :
    hardScore G T (canonical l) = (gadgetCost G T l : ℝ) := by
  rw [hardScore_eq]
  simp only [gadgetCost,Nat.cast_add,Nat.cast_sum]

lemma cut_sum_nat (G : Graph n) (f : Fin n → Fin 3) :
    (∑ j : Fin G.length, (if f (G.get j).1 = f (G.get j).2 then 0 else 1 : Nat)) = cut G f := by
  exact_mod_cast cut_sum G f

lemma copies_sum (G : Graph n) (T : Fin 3 → Fin n) (h : Fin 3 → Nat) :
    (∑ a : Copies G T, h a.1) = ∑ i, 2 * degree G (T i) * h i := by
  simp [Copies,Fintype.sum_sigma,Nat.mul_comm]

lemma penalized_parts (G : Graph n) (T : Fin 3 → Fin n) (f : Fin n → Fin 3) :
    (∑ j : Fin G.length, 2 * (if f (G.get j).1 = f (G.get j).2 then 0 else 1)) +
      (∑ a : Copies G T, (2 + (if a.1 = 0 then 0 else 1) +
        (if f (T a.1) = a.1 then 0 else 1))) = penalized G T f := by
  rw [← Finset.mul_sum,cut_sum_nat]
  rw [copies_sum G T (fun i => 2 + (if i = 0 then 0 else 1) +
    (if f (T i) = i then 0 else 1))]
  simp only [penalized,terminalBase,Fin.sum_univ_three]
  split_ifs <;> omega

end AnchorCut
