import HistorySpectrum

namespace HistorySpectrum

/-- The number of subdiagrams with a bound on the first row. -/
def rowCount : List ℕ → ℕ → ℕ
  | [], _ => 1
  | a :: tail, cap => ∑ j : Fin (min a cap + 1), rowCount tail j.val

abbrev Vector (h w : ℕ) := Fin h → Fin (w+1)
abbrev Bounded {h w} (s : Vector h w) (cap : ℕ) :=
  {f : Vector h w // Antitone f ∧ (∀ i, f i ≤ s i) ∧ ∀ i, (f i).val ≤ cap}

private def splitRows {h w} (s : Vector (h+1) w) (cap : ℕ) :
    Bounded s cap ≃ Σ j : Fin (min (s 0).val cap+1), Bounded (fun i => s i.succ) j.val where
  toFun f := ⟨⟨(f.val 0).val,Nat.lt_succ_of_le (le_min (f.property.2.1 0) (f.property.2.2 0))⟩,
    ⟨fun i => f.val i.succ, fun _ _ le => f.property.1 (Fin.succ_le_succ_iff.mpr le),
      fun i => f.property.2.1 i.succ,fun i => f.property.1 (Fin.zero_le i.succ)⟩⟩
  invFun p := by
    let j : Fin (w+1) := ⟨p.1.val,lt_of_le_of_lt
      ((Nat.le_of_lt_succ p.1.isLt).trans (min_le_left ..)) (s 0).isLt⟩
    let f : Vector (h+1) w := Fin.cons (α := fun _ => Fin (w+1)) j p.2.val
    have first : f 0 = j := Fin.cons_zero ..
    have rest (i : Fin h) : f i.succ = p.2.val i := Fin.cons_succ ..
    refine ⟨f,?_,?_,?_⟩
    · intro i l
      refine Fin.cases (fun _ => ?_) (fun i => ?_) i
      · refine Fin.cases (le_refl _) (fun l => ?_) l
        rw [first,rest]
        exact p.2.property.2.2 l
      · refine Fin.cases (fun no => False.elim (by simp at no)) (fun l hl => ?_) l
        rw [rest,rest]
        exact p.2.property.1 (Fin.succ_le_succ_iff.mp hl)
    · exact Fin.cases (by rw [first]; exact (Nat.le_of_lt_succ p.1.isLt).trans (min_le_left ..))
        (fun i => by rw [rest]; exact p.2.property.2.1 i)
    · have le := (Nat.le_of_lt_succ p.1.isLt).trans (min_le_right ..)
      exact Fin.cases (by rw [first]; exact le) (fun i => by rw [rest]; exact (p.2.property.2.2 i).trans le)
  left_inv f := by
    apply Subtype.ext
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  right_inv p := by rcases p with ⟨j,f⟩; rfl

theorem rowCount_correct {w} (h : ℕ) (s : Vector h w) (cap : ℕ) :
    Nat.card (Bounded s cap) = rowCount (List.ofFn (fun i => (s i).val)) cap := by
  classical
  induction h generalizing cap with
  | zero =>
    have : Unique (Bounded s cap) :=
      ⟨⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩,
        fun _ => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
    simp [rowCount]
  | succ h ih =>
    rw [Nat.card_congr (splitRows s cap),Nat.card_sigma,List.ofFn_succ,rowCount]
    exact Finset.sum_congr rfl (fun i _ => ih (fun j => s j.succ) i.val)

/-- The finite arithmetic recurrence directly evaluates the history count. -/
theorem histories_eq_rowCount {n : ℕ} {g : List ℕ} {s : Ceiling n} (encoded : Encodes g s) :
    Nat.card (History n g) = rowCount (List.ofFn (fun i => (s i).val)) n := by
  let equiv : Inside s ≃ Bounded s n :=
    ⟨fun f => ⟨f.val,f.property.1,f.property.2,fun i => Nat.le_of_lt_succ (f.val i).isLt⟩,
     fun f => ⟨f.val,f.property.1,f.property.2.1⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Nat.card_congr ((historyEquiv encoded).trans equiv)).trans (rowCount_correct _ s n)

theorem rowCount_cons (a : ℕ) (rows : List ℕ) (c : ℕ) :
    rowCount (a::rows) c = ∑ j ∈ Finset.range (min a c+1), rowCount rows j := by
  rw [rowCount,Fin.sum_univ_eq_sum_range]

theorem cap_mono (rows : List ℕ) : Monotone (rowCount rows) := by
  intro a b hab
  cases rows with
  | nil => rfl
  | cons w rest =>
    rw [rowCount_cons,rowCount_cons]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- An independent rectangular choice for a new block of equal rows gives
the binomial lower bound used by the inverse enumeration. -/
theorem block_lower (tail : List ℕ) (old width height c : ℕ) (fit : c ≤ width) :
    (c+height).choose height * rowCount tail old ≤
      rowCount (List.replicate height (old+width) ++ tail) (old+c) := by
  induction height generalizing c with
  | zero => simpa using cap_mono tail (Nat.le_add_right old c)
  | succ b ih =>
    rw [List.replicate_succ,List.cons_append,rowCount_cons,Nat.min_eq_right (by omega)]
    let rows := List.replicate b (old+width) ++ tail
    have part : (∑ j ∈ Finset.range (c+1), (j+b).choose b * rowCount tail old) ≤
        ∑ j ∈ Finset.range (c+1), rowCount rows (old+j) :=
      Finset.sum_le_sum (fun j hj => ih j (by have := Finset.mem_range.mp hj; omega))
    rw [← Finset.sum_mul, Nat.sum_range_add_choose] at part
    have all := Finset.sum_range_add (fun j => rowCount rows j) old (c+1)
    change _ ≤ ∑ j ∈ Finset.range (old+c+1), rowCount rows j
    rw [Nat.add_assoc,all]
    exact part.trans (Nat.le_add_left ..)

def cornerWidth (cs : List (ℕ × ℕ)) : ℕ := (cs.map Prod.fst).sum

def cornerRows : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (a,b)::cs => List.replicate b (cornerWidth cs + a) ++ cornerRows cs

def cornerWeight (cs : List (ℕ × ℕ)) : ℕ :=
  (cs.map (fun p => (p.1+p.2).choose p.2)).prod

theorem corner_weight_le (cs : List (ℕ × ℕ)) :
    cornerWeight cs ≤ rowCount (cornerRows cs) (cornerWidth cs) := by
  induction cs with
  | nil => simp [cornerWeight,cornerRows,rowCount]
  | cons p cs ih =>
    obtain ⟨a,b⟩ := p
    have step := block_lower (cornerRows cs) (cornerWidth cs) a b a le_rfl
    have mul := Nat.mul_le_mul_left ((a+b).choose b) ih
    simpa [cornerWeight,cornerWidth,cornerRows,Nat.add_comm] using mul.trans step

end HistorySpectrum
