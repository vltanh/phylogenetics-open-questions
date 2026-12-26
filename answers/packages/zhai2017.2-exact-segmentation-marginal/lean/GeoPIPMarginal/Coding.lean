import GeoPIPMarginal.Defs

namespace GeoPIPMarginal

open scoped BigOperators

/-- Every concrete weak composition decodes from its canonical code. -/
theorem decode_encode (xs : List ℕ) : decode (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | zero => simpa [encode, decode, List.replicate_succ] using congrArg (List.cons 0) ih
    | succ a =>
      simpa [encode, decode, decodeTail] using congrArg (List.cons (a + 1)) ih

theorem encode_zero_prefix (r : ℕ) (xs : List ℕ) :
    encode (List.replicate r 0 ++ xs) = ((encode xs).1 + r, (encode xs).2) := by
  induction r with
  | zero => simp [encode]
  | succ r ih => simp [List.replicate_succ, encode, ih, Nat.add_assoc]

theorem encode_decodeTail (xs : List (ℕ × ℕ)) :
    encode (decodeTail xs) = (0, xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨a, r⟩
    simp [decodeTail, encode, encode_zero_prefix, ih]

/-- Canonical codes neither omit nor duplicate raw latent segmentations. -/
theorem encode_decode (c : Code) : encode (decode c) = c := by
  rcases c with ⟨r, xs⟩
  simp [decode, encode_zero_prefix, encode_decodeTail]

def codeEquiv : List ℕ ≃ Code where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

theorem decodeTail_length (xs : List (ℕ × ℕ)) :
    (decodeTail xs).length = xs.length + (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [decodeTail]
  | cons a xs ih =>
    rcases a with ⟨a, r⟩
    simp [decodeTail, ih]
    omega

theorem decode_length (c : Code) : (decode c).length = c.2.length + emptyCount c := by
  simp [decode, decodeTail_length, emptyCount]
  omega

theorem decode_sum (c : Code) :
    (decode c).sum = (c.2.map (fun a => a.1 + 1)).sum := by
  rcases c with ⟨r, xs⟩
  have h : (decodeTail xs).sum = (xs.map (fun a => a.1 + 1)).sum := by
    induction xs with
    | nil => simp [decodeTail]
    | cons a xs ih =>
      rcases a with ⟨a, s⟩
      simp [decodeTail, ih]
  simpa [decode] using h

theorem rawProduct_zero_prefix (e : ℝ) (b : ℕ → ℕ → ℝ) (i r : ℕ) (xs : List ℕ) :
    rawProduct e b i (List.replicate r 0 ++ xs) = e ^ r * rawProduct e b i xs := by
  induction r with
  | zero => simp [rawProduct]
  | succ r ih => simp [List.replicate_succ, rawProduct, ih, pow_succ]; ring

theorem rawProduct_decodeTail (e : ℝ) (b : ℕ → ℕ → ℝ)
    (i : ℕ) (xs : List (ℕ × ℕ)) :
    rawProduct e b i (decodeTail xs) =
      e ^ (xs.map Prod.snd).sum * visibleProduct b i xs := by
  induction xs generalizing i with
  | nil => simp [decodeTail, rawProduct, visibleProduct]
  | cons a xs ih =>
    rcases a with ⟨a, r⟩
    simp [decodeTail, rawProduct, rawProduct_zero_prefix, ih, visibleProduct, pow_add]
    ring

theorem rawProduct_decode (e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ) (c : Code) :
    rawProduct e b i (decode c) = e ^ emptyCount c * visibleProduct b i c.2 := by
  simp [decode, rawProduct_zero_prefix, rawProduct_decodeTail, emptyCount, pow_add]
  ring

/-- The geometric exponent counts every latent block, including zero-length ones. -/
theorem rawWeight_factor (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ)
    (c : Code) (hc : c.2 ≠ []) :
    rawWeight rho e b i (decode c) =
      (rho * (1 - rho) ^ (c.2.length - 1) * visibleProduct b i c.2) *
        ((1 - rho) * e) ^ emptyCount c := by
  have hk : 0 < c.2.length := List.length_pos_iff.mpr hc
  have hd : decode c ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [decode_length] at hlen
    simp only [List.length_nil] at hlen
    omega
  have hexp : (decode c).length - 1 = (c.2.length - 1) + emptyCount c := by
    rw [decode_length]
    omega
  rw [rawWeight, if_neg hd, hexp, rawProduct_decode, pow_add, mul_pow]
  ring

theorem codeOf_tail_length (xs : List ℕ) (r : Runs xs.length) :
    (codeOf xs r).2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [codeOf] using congrArg Nat.succ (ih r.2)

theorem codeOf_blocks (xs : List ℕ) (r : Runs xs.length) :
    (codeOf xs r).2.map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [codeOf, ih r.2]

theorem codeOf_emptyCount (xs : List ℕ) (r : Runs xs.length) :
    emptyCount (codeOf xs r) = runCount xs.length r := by
  induction xs with
  | nil =>
    change Nat.add r 0 = r
    exact Nat.add_zero _
  | cons a xs ih =>
    change r.1 + ((codeOf xs r.2).1 + ((codeOf xs r.2).2.map Prod.snd).sum) =
      r.1 + runCount xs.length r.2
    have h := ih r.2
    exact congrArg (r.1 + ·) h

theorem runWeight_power (s : ℝ) (k : ℕ) (r : Runs k) :
    runWeight s k r = s ^ runCount k r := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runWeight, runCount, ih, pow_add]

/-- Surjectivity for each raw code supplies its positive skeleton and all zero runs. -/
theorem codeOf_surjective (c : Code) :
    ∃ (xs : List ℕ) (r : Runs xs.length), codeOf xs r = c := by
  rcases c with ⟨r, ps⟩
  induction ps generalizing r with
  | nil => exact ⟨[], r, rfl⟩
  | cons p ps ih =>
    rcases p with ⟨a, s⟩
    obtain ⟨xs, z, hz⟩ := ih s
    refine ⟨a :: xs, (r, z), ?_⟩
    simp [codeOf, hz]

/-- Once the positive skeleton is fixed, the zero-run coordinates are unique. -/
theorem codeOf_injective (xs : List ℕ) : Function.Injective (codeOf xs) := by
  induction xs with
  | nil => intro r s h; exact congrArg Prod.fst h
  | cons a xs ih =>
    intro r s h
    have h0 : r.1 = s.1 := congrArg (fun c : Code => c.1) h
    have htail := congrArg Prod.snd h
    change (a, (codeOf xs r.2).1) :: (codeOf xs r.2).2 =
      (a, (codeOf xs s.2).1) :: (codeOf xs s.2).2 at htail
    have hp := List.cons.inj htail
    have hc : codeOf xs r.2 = codeOf xs s.2 :=
      Prod.ext (congrArg Prod.snd hp.1) hp.2
    exact Prod.ext h0 (ih hc)

theorem visibleProduct_codeOf (b : ℕ → ℕ → ℝ) (i : ℕ)
    (xs : List ℕ) (r : Runs xs.length) :
    visibleProduct b i (codeOf xs r).2 =
      blockProduct b i (xs.map (· + 1)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => simp [codeOf, visibleProduct, blockProduct, ih]

theorem map_pred_succ (xs : List ℕ) (h : ∀ a ∈ xs, 0 < a) :
    (xs.map (· - 1)).map (· + 1) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : 0 < a := h a (by simp)
    have hx : ∀ x ∈ xs, 0 < x := fun x hx => h x (by simp [hx])
    simp only [List.map_cons, ih hx]
    congr 1
    omega

theorem pred_succ_blocks {n : ℕ} (c : Composition n) :
    (c.blocks.map (· - 1)).map (· + 1) = c.blocks :=
  map_pred_succ c.blocks (fun _ h => c.blocks_pos h)

/-- A canonical history has exactly the observed total length. -/
theorem canonical_sum {n : ℕ} (c : Composition n) (r : Runs (c.blocks.map (· - 1)).length) :
    (decode (codeOf (c.blocks.map (· - 1)) r)).sum = n := by
  calc
    (decode (codeOf (c.blocks.map (· - 1)) r)).sum =
        (((codeOf (c.blocks.map (· - 1)) r).2.map Prod.fst).map (· + 1)).sum := by
          simp only [decode_sum, List.map_map, Function.comp_def]
    _ = ((c.blocks.map (· - 1)).map (· + 1)).sum := by rw [codeOf_blocks]
    _ = n := by rw [pred_succ_blocks, c.blocks_sum]

/-- Every weak composition of the observed length has canonical positive blocks and zero runs. -/
theorem raw_history_has_canonical {n : ℕ} (xs : List ℕ) (hx : xs.sum = n) :
    ∃ (c : Composition n) (r : Runs (c.blocks.map (· - 1)).length),
      decode (codeOf (c.blocks.map (· - 1)) r) = xs := by
  obtain ⟨sk, r, hr⟩ := codeOf_surjective (encode xs)
  have hdecode : decode (codeOf sk r) = xs := by rw [hr, decode_encode]
  have hsum : (sk.map (· + 1)).sum = n := by
    have hb := congrArg (fun z : List ℕ => (z.map (· + 1)).sum) (codeOf_blocks sk r)
    have hc : (decode (codeOf sk r)).sum = (sk.map (· + 1)).sum := by
      simpa only [decode_sum, List.map_map, Function.comp_def] using hb
    rw [← hc, hdecode, hx]
  let c : Composition n := {
    blocks := sk.map (· + 1)
    blocks_pos := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨z, _, rfl⟩
      omega
    blocks_sum := hsum }
  have hblocks : c.blocks.map (· - 1) = sk := by
    simp [c, List.map_map, Function.comp_def]
  refine ⟨c, ?_⟩
  rw [hblocks]
  exact ⟨r, hdecode⟩

/-- Two canonical encodings of one raw history have the same positive composition. -/
theorem raw_history_unique_composition {n : ℕ} (c d : Composition n)
    (r : Runs (c.blocks.map (· - 1)).length)
    (s : Runs (d.blocks.map (· - 1)).length)
    (h : decode (codeOf (c.blocks.map (· - 1)) r) =
      decode (codeOf (d.blocks.map (· - 1)) s)) : c = d := by
  have hc := congrArg encode h
  simp only [encode_decode] at hc
  have hb := congrArg (fun z : Code => z.2.map Prod.fst) hc
  simp only [codeOf_blocks] at hb
  have hp := congrArg (List.map (fun a : ℕ => a + 1)) hb
  rw [pred_succ_blocks, pred_succ_blocks] at hp
  exact Composition.ext hp

/-- A fixed positive composition gives a one-to-one parametrization by empty runs. -/
theorem canonical_runs_injective (xs : List ℕ) :
    Function.Injective (fun r : Runs xs.length => decode (codeOf xs r)) := by
  intro r s h
  apply codeOf_injective xs
  have hc := congrArg encode h
  simpa only [encode_decode] using hc

end GeoPIPMarginal
