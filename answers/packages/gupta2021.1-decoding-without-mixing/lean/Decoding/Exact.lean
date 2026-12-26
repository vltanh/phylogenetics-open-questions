module
public import Decoding.Matched
public import Decoding.Given
public import Decoding.Modes

@[expose] public noncomputable section

namespace Decoding

section
variable {b : ℕ}

private lemma column_bit_eq (u z : Fin b → Bool) (x : Fin 2 × Fin b) :
    columnAt (asAlignment u) x = columnAt (asAlignment z) x ↔ u x.2 = z x.2 := by
  rw [Blocks.column_bit, Blocks.column_bit]
  obtain ⟨r,i⟩ := x
  fin_cases r <;> cases u i <;> cases z i <;> simp [Finset.ext_iff]

private lemma bit_freq (bits : List (Fin b → Bool)) (z : Fin b → Bool)
    (x : Fin 2 × Fin b) :
    frequency (bits.map asAlignment) (columnAt (asAlignment z) x) =
      ((bits.filter (fun u => decide (u x.2 = z x.2))).length : ℝ) / bits.length := by
  rw [frequency, List.filter_map, List.length_map, List.length_map]
  congr 3
  apply List.filter_congr
  intro u _
  simp [atIff (Blocks.valid u) (Blocks.valid z), column_bit_eq]

private lemma bit_present (bits : List (Fin b → Bool)) (i : Fin b)
    (hit : SupportedPath (blockRows b) (bits.map asAlignment) (asAlignment (fun _ => true))) :
    ∃ u ∈ bits, u i = true := by
  let z := fun _ : Fin b => true
  have hc := Blocks.matched_mem z i rfl
  obtain ⟨pre,post,h⟩ := List.mem_iff_append.mp hc
  obtain ⟨sample, hs, before, after, he, _⟩ := hit.2 pre post _ h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
  refine ⟨u,hu,(column_bit_eq u z (0,i)).mp ?_⟩
  rw [atOfMem (Blocks.valid z) hc (by simp : (0,i) ∈ ({(0,i),(1,i)} : Finset (Fin 2 × Fin b)))]
  exact atOfMem (Blocks.valid u) (List.mem_iff_append.mpr ⟨before,after,he⟩) (by simp)

private lemma count_complement (bits : List (Fin b → Bool)) (i : Fin b) :
    (bits.filter (fun z => z i)).length + (bits.filter (fun z => !(z i))).length =
      bits.length := by
  induction bits with
  | nil => rfl
  | cons z zs ih => cases h : z i <;> simp [h] <;> omega
end

/-- A tie in even one block permits a distinct optimal alignment whenever
the matched alignment is optimal. -/
theorem exactDecoderIff {b : ℕ} (blocks : 1 ≤ b) (bits : List (Fin b → Bool)) :
    (let trace := bits.map asAlignment
     let B := asAlignment (fun _ : Fin b => true)
     IsDecoder (blockRows b) trace B ∧
       ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) ↔
      ∀ i : Fin b, bits.length < 2 * (bits.filter (fun z => z i)).length := by
  refine ⟨?_,matchedPath blocks bits⟩
  rintro ⟨opt,unique⟩ i
  by_contra! h
  have hc := count_complement bits i
  have hpos : 0 < bits.length := by
    obtain ⟨u,hu,_⟩ := bit_present bits i opt.1
    exact List.length_pos_iff_exists_mem.mpr ⟨u,hu⟩
  have hsplit : 0 < (bits.filter (fun z => !(z i))).length := by omega
  obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp hsplit
  obtain ⟨hu,hui⟩ := List.mem_filter.mp hu
  let alt := fun j : Fin b => decide (j ≠ i)
  let z := fun _ : Fin b => true
  have feasible : SupportedPath (blockRows b) (bits.map asAlignment) (asAlignment alt) := by
    apply Blocks.recombine
    intro j
    by_cases hj : j = i
    · subst j
      exact ⟨u,hu,by simpa [alt] using hui⟩
    · simpa [alt,hj] using bit_present bits j opt.1
  have le : score (bits.map asAlignment) (asAlignment z) ≤
      score (bits.map asAlignment) (asAlignment alt) := by
    rw [scoreAt (Blocks.valid _), scoreAt (Blocks.valid _)]
    apply Finset.sum_le_sum
    intro x _
    rw [bit_freq, bit_freq]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    by_cases hx : x.2 = i
    · simp [z,alt,hx]
      omega
    · simp [z,alt,hx]
  have eq := unique _ ⟨feasible,fun C hC => (opt.2 C hC).trans le⟩
  have mem : (0,i) ∈ Finset.univ.filter (fun x =>
      columnAt (asAlignment alt) x ≠ columnAt (asAlignment z) x) := by
    simp [column_bit_eq,alt,z]
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,mem⟩)) eq

open Modes

private lemma product_blocks (b : ℕ) (z : Bool) (F : Fin b → Bool → ℝ) :
    mean (blockLaw b z) (fun x => ∏ i, F i (x i)) =
      ∏ i, mean (bernoulli (matchProb z)) (F i) := by
  let f (i : Fin b) (x : Bool) :=
    (if x then matchProb z else 1 - matchProb z) * F i x
  have h (i : Fin b) : mean (bernoulli (matchProb z)) (F i) = ∑ x : Bool, f i x := by
    simp [f,mean_bernoulli]
  simp only [mean_block,h,Fintype.prod_sum f,f,Finset.prod_mul_distrib]

private lemma product_traces (b : ℕ) (zs : List Bool) (F : Fin b → List Bool → ℝ) :
    mean (fixedTrace b zs) (fun bits => ∏ i, F i (bits.map (fun z => z i))) =
      ∏ i, mean (oneBlock zs) (F i) := by
  induction zs generalizing F with
  | nil => simp [fixedTrace,oneBlock,mean_atom]
  | cons z zs ih =>
    simp only [fixedTrace, oneBlock, mean_bind, mean_atom, List.map_cons]
    have step (x : Fin b → Bool) := ih (fun i xs => F i (x i :: xs))
    simp only [step]
    exact product_blocks b z (fun i u => mean (oneBlock zs) (fun xs => F i (u :: xs)))

private lemma bit_counts {b : ℕ} (bits : List (Fin b → Bool)) (i : Fin b) :
    ((bits.map (fun x => x i)).filter id).length = (bits.filter (fun x => x i)).length := by
  rw [List.filter_map, List.length_map]
  rfl

/-- The conditional success probability factors over blocks. -/
theorem exactSuccess (b : ℕ) (zs : List Bool) (blocks : 1 ≤ b) :
    mass (fixedTrace b zs) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) =
      (blockWin zs)^b := by
  classical
  let f := fun xs : List Bool => if xs.length < 2 * (xs.filter id).length then (1:ℝ) else 0
  have prod := product_traces b zs (fun _ => f)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at prod
  have hf : blockWin zs = mean (oneBlock zs) f := by
    simp [blockWin, mass, f]
    congr 1
    funext x
    split <;> simp_all [f]
  rw [hf, ←prod]
  unfold mass
  congr 1
  funext bits
  simp only [exactDecoderIff blocks]
  simp only [f, List.length_map, bit_counts]
  split
  · rename_i h
    exact (Finset.prod_eq_one (fun i _ => ite_eq_left (h i))).symm
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end Decoding
