module

public import SparseBirooted.Padding

@[expose] public section

namespace SparseBirooted

variable {α : Type}

/-- `thm:anchor` Each cherry contributes one record. -/
theorem padInput_length (Q : List (Quartet α)) (x a : α) (p : Nat) :
    (padInput Q x a p).length = Q.length + p := by
  simp [padInput]

attribute [simp] padInput_length

/-- `thm:anchor` Each cherry contributes two taxa. -/
theorem padTaxa_length (L : List α) (p : Nat) :
    (padTaxa L p).length = L.length + 2*p := by
  have h : ((List.range p).flatMap (fun i => [Sum.inr (i,false), Sum.inr (i,true)] : Nat → List (Padded α))).length = 2*p := by
    induction p with
    | zero => simp
    | succ p ih => simp [List.range_succ, List.flatMap_append,ih,Nat.mul_succ]
  simpa [padTaxa] using congrArg (L.length + ·) h

attribute [simp] padTaxa_length

@[simp] theorem padTaxa_succ (L : List α) (p : Nat) :
    padTaxa L (p+1) = padTaxa L p ++ [.inr (p,false),.inr (p,true)] := by
  simp [padTaxa,List.range_succ,List.flatMap_append,List.append_assoc]

/-- `thm:anchor` Padded taxon names remain distinct. -/
theorem nodup_padTaxa (L : List α) (hL : L.Nodup) (p : Nat) :
    (padTaxa L p).Nodup := by
  induction p with
  | zero => simpa [padTaxa,List.Nodup,List.pairwise_map] using hL
  | succ p ih =>
    rw [padTaxa_succ,List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro u hu v hv huv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · subst u
      have := (mem_padTaxa_inr L p p false).1 hu
      omega
    · subst u
      have := (mem_padTaxa_inr L p p true).1 hu
      omega

@[simp] theorem quartet_map_inl_eq (q r : Quartet α) :
    q.map (Sum.inl : α → Padded α) = r.map Sum.inl ↔ q = r := by
  cases q
  cases r
  simp [Quartet.map,Quartet.mk.injEq]

/-- `thm:anchor` Padding preserves distinct records. -/
theorem nodup_padInput (Q : List (Quartet α)) (hQ : Q.Nodup) (x a : α) (p : Nat) :
    (padInput Q x a p).Nodup := by
  induction p with
  | zero => simpa [padInput,List.Nodup,List.pairwise_map] using hQ
  | succ p ih =>
    have hs : padInput Q x a (p+1) = padInput Q x a p ++ [padQuartet x a p] := by
      simp [padInput,List.range_succ,List.append_assoc]
    rw [hs,List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro u hu v hv huv
    have hvp : v = padQuartet x a p := by simpa using hv
    subst v
    subst u
    simp only [padInput,List.mem_append,List.mem_map] at hu
    rcases hu with ⟨q,hq,heq⟩ | ⟨i,hi,heq⟩
    · have hc := congrArg Quartet.c heq
      simp [Quartet.map,padQuartet] at hc
    · have hc := congrArg Quartet.c heq
      have hip : i = p := by simpa [padQuartet] using hc
      subst i
      have := List.mem_range.mp hi
      omega

@[simp] theorem uses_map_inl (q : Quartet α) (v : α) :
    (q.map (Sum.inl : α → Padded α)).Uses (.inl v) ↔ q.Uses v := by
  simp [Quartet.Uses,Quartet.map]

@[simp] theorem uses_pad_inl (x a v : α) (i : Nat) :
    (padQuartet x a i).Uses (.inl v) ↔ v = x ∨ v = a := by
  simp [padQuartet,Quartet.Uses]

/-- `thm:anchor` The frequency of the other reference is unchanged. -/
theorem rare_occurrences [DecidableEq α] (Q : List (Quartet α))
    (x y a : α) (hyx : y ≠ x) (hya : y ≠ a) (p : Nat) :
    occurrences (.inl y) (padInput Q x a p) = occurrences y Q := by
  simp [occurrences,padInput,List.countP_map,Function.comp_def,uses_map_inl,uses_pad_inl,hyx,hya]

attribute [simp] rare_occurrences

/-- `thm:anchor` The common reference gains one occurrence per cherry. -/
theorem common_occurrences [DecidableEq α] (Q : List (Quartet α))
    (x a : α) (p : Nat) :
    occurrences (.inl x) (padInput Q x a p) = occurrences x Q + p := by
  simp [occurrences,padInput,List.countP_map,Function.comp_def,uses_map_inl,uses_pad_inl]

attribute [simp] common_occurrences

theorem pad_valid (x a : α) (hxa : x ≠ a) (i : Nat) : (padQuartet x a i).Valid := by
  simp [padQuartet,Quartet.Valid,hxa]

theorem map_valid (q : Quartet α) (h : q.Valid) :
    (q.map (Sum.inl : α → Padded α)).Valid := by
  simpa [Quartet.map,Quartet.Valid] using h

/-- `thm:anchor` Padding preserves quartet validity. -/
theorem all_valid (Q : List (Quartet α)) (x a : α) (hxa : x ≠ a)
    (hQ : ∀ q ∈ Q, q.Valid) (p : Nat) : ∀ q ∈ padInput Q x a p, q.Valid := by
  intro q hq
  simp only [padInput,List.mem_append,List.mem_map] at hq
  rcases hq with ⟨q',hq',rfl⟩ | ⟨i,hi,rfl⟩
  · exact map_valid q' (hQ q' hq')
  · exact pad_valid x a hxa i

/-- `thm:anchor` The reference pair still covers the records. -/
theorem preserves_birooted (Q : List (Quartet α)) (x y a : α)
    (hQ : ∀ q ∈ Q, q.Uses x ∨ q.Uses y) (p : Nat) :
    ∀ q ∈ padInput Q x a p, q.Uses (.inl x) ∨ q.Uses (.inl y) := by
  intro q hq
  simp only [padInput,List.mem_append,List.mem_map] at hq
  rcases hq with ⟨q',hq',rfl⟩ | ⟨i,hi,rfl⟩
  · simpa using hQ q' hq'
  · exact Or.inl ((uses_pad_inl ..).2 (Or.inl rfl))

/-- `thm:anchor` Each quartet retains exactly one reference under that hypothesis. -/
theorem preserves_exactly_one_root (Q : List (Quartet α)) (x y a : α)
    (hyx : y ≠ x) (hya : y ≠ a)
    (hQ : ∀ q ∈ Q, (q.Uses x ∨ q.Uses y) ∧ ¬ (q.Uses x ∧ q.Uses y)) (p : Nat) :
    ∀ q ∈ padInput Q x a p,
      (q.Uses (.inl x) ∨ q.Uses (.inl y)) ∧ ¬ (q.Uses (.inl x) ∧ q.Uses (.inl y)) := by
  intro q hq
  simp only [padInput,List.mem_append,List.mem_map] at hq
  rcases hq with ⟨q',hq',rfl⟩ | ⟨i,hi,rfl⟩
  · simpa using hQ q' hq'
  · simp [uses_pad_inl,hyx,hya]

/-- `thm:anchor` Padding uses every taxon when the input does. -/
theorem active_padding (L : List α) (Q : List (Quartet α)) (x a : α)
    (hactive : ∀ v ∈ L, ∃ q ∈ Q, q.Uses v) (p : Nat) :
    ∀ v ∈ padTaxa L p, ∃ q ∈ padInput Q x a p, q.Uses v := by
  intro v hv
  cases v with
  | inl b =>
    obtain ⟨q,hq,hb⟩ := hactive b ((mem_padTaxa_inl ..).1 hv)
    refine ⟨q.map Sum.inl,mem_padInput_old Q x a p q hq,?_⟩
    exact (uses_map_inl q b).2 hb
  | inr ib =>
    obtain ⟨i,b⟩ := ib
    have hi := (mem_padTaxa_inr L p i b).1 hv
    refine ⟨padQuartet x a i,mem_padInput_new Q x a p i hi,?_⟩
    cases b <;> simp [padQuartet,Quartet.Uses]

/-- `thm:anchor` Every fresh label co-occurs with the ordinary anchor. -/
theorem fresh_adjacent (Q : List (Quartet α)) (x y a : α)
    (hax : a ≠ x) (hay : a ≠ y) (p i : Nat) (hi : i < p) (b : Bool) :
    Adjacent (.inl x) (.inl y) (.inl a) (.inr (i,b)) (padInput Q x a p) := by
  refine ⟨by simpa, by simpa, by simp, by simp, by simp, padQuartet x a i, ?_, ?_, ?_⟩
  · exact mem_padInput_new Q x a p i hi
  · simp [Quartet.Uses,padQuartet]
  · cases b <;> simp [Quartet.Uses,padQuartet]

theorem old_adjacency (Q : List (Quartet α)) (x y a u v : α) (p : Nat)
    (h : Adjacent x y u v Q) :
    Adjacent (.inl x) (.inl y) (.inl u) (.inl v) (padInput Q x a p) := by
  rcases h with ⟨hux,huy,hvx,hvy,huv,q,hq,hu,hv⟩
  refine ⟨by simpa,by simpa,by simpa,by simpa,by simpa,q.map Sum.inl,?_,?_,?_⟩
  · exact mem_padInput_old Q x a p q hq
  · exact (uses_map_inl ..).2 hu
  · exact (uses_map_inl ..).2 hv

theorem lift_reaches (Q : List (Quartet α)) (x y a u v : α) (p : Nat)
    (h : Reaches x y Q u v) :
    Reaches (.inl x) (.inl y) (padInput Q x a p) (.inl u) (.inl v) := by
  induction h with
  | refl => exact Reaches.refl _
  | step h he ih => exact Reaches.step ih (old_adjacency Q x y a _ _ p he)

/-- `thm:anchor` Connectivity from the anchor survives padding. -/
theorem connected_padding (L : List α) (Q : List (Quartet α)) (x y a : α)
    (hax : a ≠ x) (hay : a ≠ y) (h : ConnectedFrom L Q x y a) (p : Nat) :
    ConnectedFrom (padTaxa L p) (padInput Q x a p) (.inl x) (.inl y) (.inl a) := by
  intro v hv hvx hvy
  cases v with
  | inl b =>
    apply lift_reaches Q x y a a b p
    exact h b ((mem_padTaxa_inl ..).1 hv) (fun e => hvx (congrArg Sum.inl e))
      (fun e => hvy (congrArg Sum.inl e))
  | inr ib =>
    obtain ⟨i,b⟩ := ib
    have hi := (mem_padTaxa_inr ..).1 hv
    exact Reaches.step (Reaches.refl _) (fresh_adjacent Q x y a hax hay p i hi b)

/-- `thm:anchor` Choosing the padding from the rare frequency enforces a power bound. -/
theorem polynomial_padding [DecidableEq α] (L : List α) (Q : List (Quartet α))
    (x y a : α) (hx : x ∈ L) (ha : a ∈ L) (hyx : y ≠ x) (hya : y ≠ a) (d : Nat) :
    let p := occurrences y Q ^ d
    (Consistent (padTaxa L p) (padInput Q x a p) ↔ Consistent L Q) ∧
    occurrences (.inl y) (padInput Q x a p) = occurrences y Q ∧
    occurrences (.inl y) (padInput Q x a p) ^ d ≤ (padTaxa L p).length ∧
    (padTaxa L p).length = L.length + 2 * occurrences y Q ^ d ∧
    (padInput Q x a p).length = Q.length + occurrences y Q ^ d := by
  dsimp
  refine ⟨padding_iff L Q x a hx ha _, rare_occurrences Q x y a hyx hya _, ?_,
    padTaxa_length L _,padInput_length Q x a _⟩
  rw [rare_occurrences Q x y a hyx hya, padTaxa_length]
  omega

theorem occurrence_le_length [DecidableEq α] (Q : List (Quartet α)) (y : α) :
    occurrences y Q ≤ Q.length := List.countP_le_length

theorem power_mono (r m d : Nat) (h : r ≤ m) : r^d ≤ m^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- `thm:anchor` The output lengths have polynomial upper bounds for fixed exponent. -/
theorem polynomial_size [DecidableEq α] (L : List α) (Q : List (Quartet α))
    (x y a : α) (d : Nat) :
    (padTaxa L (occurrences y Q ^ d)).length ≤ L.length + 2 * Q.length ^ d ∧
    (padInput Q x a (occurrences y Q ^ d)).length ≤ Q.length + Q.length ^ d := by
  have h := power_mono (occurrences y Q) Q.length d (occurrence_le_length Q y)
  simp only [padTaxa_length,padInput_length]
  omega

end SparseBirooted
