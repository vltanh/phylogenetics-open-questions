module
public import AlignmentScores.Shift
public import AlignmentScores.Split

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

lemma pars_append {n r : ℕ} (t : Tree n) (A B : List (Column n r)) :
    alignmentParsimony t (A ++ B) = alignmentParsimony t A + alignmentParsimony t B := by
  simp [alignmentParsimony]

lemma pars_cons {n r : ℕ} (t : Tree n) (x : Column n r) (A : List (Column n r)) :
    alignmentParsimony t (x::A) = siteParsimony t x + alignmentParsimony t A := by
  simp [alignmentParsimony]

section
variable {n : ℕ}

abbrev Side (n : ℕ) := {C : Finset (Fin n) // C.Nonempty ∧ ∃ i, i ∉ C}

def edges (t : Tree n) (ht : t.valid) : List (Side n) :=
  t.edgeClades.attach.map fun s =>
    ⟨s.val,(edge_inside _ _ s.property).1,by
      obtain ⟨i,_,hi⟩ := edge_proper t ht.1 _ s.property
      exact ⟨i,hi⟩⟩

lemma edges_mem (t : Tree n) (ht : t.valid) (C : Side n) :
    C ∈ edges t ht ↔ C.val ∈ t.edgeClades := by
  constructor
  · intro mem
    obtain ⟨c,_,rfl⟩ := List.exists_of_mem_map mem
    exact c.property
  · intro h
    exact List.mem_map.mpr ⟨⟨C.val,h⟩,List.mem_attach _ _,Subtype.ext rfl⟩

def bit (C : Side n) : Column n 4 := fun i => some (if i ∈ C.val then 1 else 0)
def constCol (x : Fin 4) : Column n 4 := fun _ => some x

abbrev phase (C : Side n) : Shift n where
  lag := 1
  offset i := if i ∈ C.val then 1 else 0
  small := by intro i; split <;> decide
  first := by obtain ⟨i,hi⟩ := C.property.2; exact ⟨i,by simp [hi]⟩
  last := by obtain ⟨i,hi⟩ := C.property.1; exact ⟨i,by simp [hi]⟩

abbrev encode (C : Side n) : Block n :=
  (phase C).block (d:=1) le_rfl fun i _ => if i ∈ C.val then 1 else 0

abbrev reveal (C : Side n) : Block n :=
  (phase C).block (d:=2) (show 1 ≤ 2 by decide) fun _ j => if j = 0 then 1 else 0

private lemma encode_original (C : Side n) : (encode C).original = [bit C] := by
  simp [Block.original_list,encode,Shift.block,List.ofFn_succ]
  rfl

private lemma reveal_original (C : Side n) :
    (reveal C).original = [constCol 1,constCol 0] := by
  simp [Block.original_list,reveal,Shift.block,List.ofFn_succ]
  exact ⟨rfl,rfl⟩

private lemma encode_neutral (C : Side n) (u : Tree n) (hu : u.valid) :
    alignmentParsimony u (encode C).output = 0 := by
  have neutral (w : Fin (encode C).width) :
      siteParsimony u ((encode C).cell w) = 0 := by
    apply constant_parsimony _ hu _ (if w.val = 1 then 1 else 0)
    intro i
    cases h : (encode C).cell w i with
    | none => exact .inl rfl
    | some x =>
      obtain ⟨j,hj,rfl⟩ := (Shift.entry _ _ _ _ _ _).mp h
      right
      by_cases hi : i ∈ C.val <;> simp [phase,hi] at hj ⊢ <;> omega
  change alignmentParsimony u (List.ofFn (encode C).cell) = 0
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  simp [alignmentParsimony,neutral]

private lemma reveal_score (C : Side n) (u : Tree n) (hu : u.valid) :
    alignmentParsimony u (reveal C).output = siteParsimony u (bit C) := by
  have neutral (w : Fin (reveal C).width) (not_mid : w.val ≠ 1) :
      siteParsimony u ((reveal C).cell w) = 0 := by
    apply constant_parsimony _ hu _ (if w.val = 0 then 1 else 0)
    intro i
    cases h : (reveal C).cell w i with
    | none => exact .inl rfl
    | some x =>
      obtain ⟨j,hj,rfl⟩ := (Shift.entry _ _ _ _ _ _).mp h
      have b := (phase C).small i
      change (phase C).offset i ≤ 1 at b
      right
      split_ifs <;> first | rfl | omega
  have mid : (reveal C).cell 1 = bit C := by
    funext i
    apply (Shift.entry _ _ _ _ _ _).mpr
    by_cases hi : i ∈ C.val
    · exact ⟨0,by simp [phase,hi],by simp [hi]⟩
    · exact ⟨1,by simp [phase,hi],by simp [hi]⟩
  have eq : (reveal C).output =
      [(reveal C).cell 0,(reveal C).cell 1,(reveal C).cell 2] := by
    rw [Block.output_list,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    rfl
  rw [eq,mid]
  simp [alignmentParsimony,neutral 0 (show (0:ℕ) ≠ 1 by decide),neutral 2 (show (2:ℕ) ≠ 1 by decide)]

def blockList (f : Side n → Block n) (cs : List (Side n)) : Block n :=
  cs.foldr (fun C A => (f C).join A) Block.empty

def signals (t u : Tree n) (ht : t.valid) (hu : u.valid) :=
  (blockList encode (edges t ht)).join (blockList reveal (edges u hu))

lemma signal_scores (t u : Tree n) (ht : t.valid) (hu : u.valid) (v : Tree n) (hv : v.valid) :
    alignmentParsimony v (signals t u ht hu).original =
      ((edges t ht).map (fun C => siteParsimony v (bit C))).sum ∧
    alignmentParsimony v (signals t u ht hu).output =
      ((edges u hu).map (fun C => siteParsimony v (bit C))).sum := by
  have zero (x : Fin 4) : siteParsimony v (constCol x) = 0 :=
    constant_parsimony v hv _ x (fun _ => .inr rfl)
  have vals (cs : List (Side n)) :
      alignmentParsimony v (blockList encode cs).original =
        (cs.map (fun C => siteParsimony v (bit C))).sum ∧
      alignmentParsimony v (blockList encode cs).output = 0 ∧
      alignmentParsimony v (blockList reveal cs).original = 0 ∧
      alignmentParsimony v (blockList reveal cs).output =
        (cs.map (fun C => siteParsimony v (bit C))).sum := by
    induction cs with
    | nil => simp [blockList,alignmentParsimony]
    | cons C cs ih =>
      unfold blockList at *
      obtain ⟨a,b,c,d⟩ := ih
      simp [encode_original,reveal_original,pars_append,pars_cons,zero,encode_neutral C v hv,
        reveal_score C v hv,a,b,c,d]
  obtain ⟨a,b,_,_⟩ := vals (edges t ht)
  obtain ⟨_,_,c,d⟩ := vals (edges u hu)
  simp [signals,pars_append,a,b,c,d]

lemma signal_strict (t u : Tree n) (ht : t.valid) (hu : u.valid) (hn : 2 ≤ n)
    (diff : ¬ sameTopology t u) :
    ((edges t ht).map (fun C => siteParsimony t (bit C))).sum <
    ((edges t ht).map (fun C => siteParsimony u (bit C))).sum := by
  have wins (C : Side n) (hc : C ∈ edges t ht) : siteParsimony t (bit C) ≤ 1 :=
    binary_display _ t ht C.val 1 0 (fun _ => rfl) (.inl ((edges_mem _ _ _).mp hc))
  apply List.sum_lt_sum
  · intro C hc
    apply (wins C hc).trans
    apply le_trans _ (observed_cost _ u hu)
    obtain ⟨i,hi⟩ := C.property.1
    obtain ⟨j,hj⟩ := C.property.2
    have two : ({0,1} : Finset (Fin 4)) ⊆ univ.filter (fun a => ∃ k, bit C k = some a) := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_filter,mem_univ,true_and]
      exact ⟨⟨j,by simp [bit,hj]⟩,⟨i,by simp [bit,hi]⟩⟩
    have := card_le_card two
    rw [card_pair (by decide)] at this
    unfold observedLower
    omega
  · obtain ⟨c,h,miss⟩ := missing_edge t u ht hu hn diff
    obtain ⟨i,_,hi⟩ := edge_proper t ht.1 _ h
    let C : Side n := ⟨c,(edge_inside _ _ h).1,i,hi⟩
    have hc : C ∈ edges t ht := (edges_mem _ _ C).mpr h
    refine ⟨C,hc,lt_of_le_of_lt (wins C hc) ?_⟩
    exact binary_miss _ u hu hn c C.property.1 C.property.2 1 0 (by decide) (fun _ => rfl) miss

lemma shared_source (t u v : Tree n) (ht : t.valid) (hu : u.valid) (hv : v.valid) :
    (signals t u ht hu).original = (signals t v ht hv).original := by
  have eq (cs : List (Side n)) : (blockList reveal cs).original =
      (List.replicate cs.length [constCol 1,constCol 0]).flatten := by
    induction cs with
    | nil => simp [blockList]
    | cons c cs ih =>
      unfold blockList at *
      simp [reveal_original,List.replicate_succ,ih]
  have len : (edges u hu).length = (edges v hv).length := by
    simp only [edges,List.length_map,List.length_attach]
    have := valid_length hu
    have := valid_length hv
    have := edge_length u
    have := edge_length v
    omega
  simp only [signals,Block.original_join,eq,len]
end

lemma signal_optima {n : ℕ} (t u : Tree n) (ht : t.valid) (hu : u.valid) (hn : 2 ≤ n) :
    UniqueMinTopology t (fun v => alignmentParsimony v (signals t u ht hu).original) ∧
      UniqueMinTopology u (fun v => alignmentParsimony v (signals t u ht hu).output) := by
  let B := signals t u ht hu
  constructor
  · intro v hv diff
    apply Nat.cast_lt.mpr
    change alignmentParsimony t B.original < alignmentParsimony v B.original
    rw [(signal_scores t u ht hu t ht).1,(signal_scores t u ht hu v hv).1]
    exact signal_strict t v ht hv hn diff
  · intro v hv diff
    apply Nat.cast_lt.mpr
    change alignmentParsimony u B.output < alignmentParsimony v B.output
    rw [(signal_scores t u ht hu u hu).2,(signal_scores t u ht hu v hv).2]
    exact signal_strict u v hu hv hn diff

lemma singleton_edge {n : ℕ} (t : Tree n) (i : Fin n) (hi : i ∈ t.leaves) :
    t.leaves = [i] ∨ ({i} : Finset (Fin n)) ∈ t.edgeClades := by
  induction t with
  | leaf x =>
    obtain rfl := List.mem_singleton.mp hi
    exact .inl rfl
  | fork l r hl hr =>
    right
    simp only [Tree.edgeClades,List.cons_append,List.mem_cons,List.mem_append]
    rcases List.mem_append.mp hi with h|h
    · rcases hl h with v|v
      · exact .inl (by simp [v])
      · exact .inr (.inr (.inl v))
    · rcases hr h with v|v
      · exact .inr (.inl (by simp [v]))
      · exact .inr (.inr (.inr v))

lemma source_injective {n : ℕ} (hn : 2 ≤ n) (t u : Tree n) (ht : t.valid) (hu : u.valid)
    (B : Block n) : Function.Injective (B.join (signals t u ht hu)).data := by
  let A := B.join (signals t u ht hu)
  intro i j eq
  have same (f : Column n 4) (h : f ∈ A.original) : f i = f j := by
    obtain ⟨x,_,rfl⟩ := List.exists_of_mem_map h
    exact congrArg some (congrFun eq x)
  have hp : ({i} : Finset (Fin n)) ∈ t.edgeClades := by
    rcases singleton_edge t i (ht.2 i) with h|h
    · have := valid_length ht
      rw [h,List.length_singleton] at this
      omega
    exact h
  obtain ⟨x,_,miss⟩ := edge_proper t ht.1 _ hp
  let C : Side n := ⟨{i},singleton_nonempty _,x,miss⟩
  have contains (cs : List (Side n)) (hc : C ∈ cs) : bit C ∈ (blockList encode cs).original := by
    induction cs with
    | nil => exact (List.not_mem_nil hc).elim
    | cons c cs ih =>
      unfold blockList
      rw [List.foldr_cons,Block.original_join,encode_original]
      rcases List.mem_cons.mp hc with a|a
      · exact List.mem_append_left _ (by simp [a])
      exact List.mem_append_right _ (ih a)
  have h : bit C ∈ A.original := by
    rw [show A = B.join (signals t u ht hu) by rfl,Block.original_join,signals,Block.original_join]
    exact List.mem_append_right _ (List.mem_append_left _ (contains _ ((edges_mem _ _ C).mpr hp)))
  by_contra neq
  have := same _ h
  simp [bit,C,Ne.symm neq] at this

end AlignmentScoresProof
