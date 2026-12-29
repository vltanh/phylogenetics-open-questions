import QuintetWords

/-! On six sorted taxa a four-set is indexed by its two omitted labels.
The six quintet words agree on overlapping entries. A finite, pruned search
checks that a sixth word is forced whenever the five others are tree words. -/
namespace QuartetSoundness.Cyclic
open List
set_option autoImplicit false
def digit (w : Word) (j : Fin 5) : Fin 3 := ![w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2] j
def pack (f : Fin 5 → Fin 3) : Word := (f 0,f 1,f 2,f 3,f 4)
theorem pack_digit (w : Word) : pack (digit w) = w := rfl

/-- An ordered five-tip caterpillar displays the split separating the first
two from the last two remaining positions. A permutation orders the leaf labels. -/
def pathCode (p : List (Fin 5)) (i : Fin 5) : Fin 3 :=
  let a := p.idxOf (i.succAbove 0)
  let b := p.idxOf (i.succAbove 1)
  let c := p.idxOf (i.succAbove 2)
  let d := p.idxOf (i.succAbove 3)
  if max a b < min c d ∨ max c d < min a b then 0
  else if max a c < min b d ∨ max b d < min a c then 1 else 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem words_from_leaf_orders :
    (((List.finRange 5).permutations'.map fun p => pack (pathCode p)).toFinset) =
      words.toFinset := by decide +kernel

/-- Position of label j after deleting label i; used only for i≠j. -/
def slot (i j : Fin 6) : Fin 5 := ⟨min 4 (if j < i then j.val else j.val-1),by omega⟩
theorem slot_succ (a : Fin 6) (j : Fin 5) : slot a (a.succAbove j) = j := by
  decide +revert

def agrees (i : Fin 6) (u : Word) (j : Fin 6) (v : Word) : Bool :=
  decide (digit u (slot i j) = digit v (slot j i))

abbrev Rows := List (Fin 6 × Word)
def lookupRow (i : Fin 6) : Rows → Word
  | [] => (0,0,0,0,0)
  | (j,v)::rest => if i=j then v else lookupRow i rest

def assembled (a : Fin 6) (seen : Rows) : Word := pack fun j =>
  digit (lookupRow (a.succAbove j) seen) (slot (a.succAbove j) a)

def search (a : Fin 6) : List (Fin 6) → Rows → Bool
  | [],seen => words.contains (assembled a seen)
  | i::left,seen => words.all fun w =>
      !(seen.all fun row => agrees i w row.1 row.2) || search a left ((i,w)::seen)

def Coherent (f : Fin 6 → Word) : Prop :=
  ∀ i j, i≠j → digit (f i) (slot i j) = digit (f j) (slot j i)

private theorem lookupRow_eq (f : Fin 6 → Word) (i : Fin 6) (seen : Rows)
    (hs : ∀ p ∈ seen, p.2=f p.1) (hm : ∃ v, (i,v) ∈ seen) : lookupRow i seen = f i := by
  induction seen with
  | nil => simp at hm
  | cons p ps ih =>
      rcases p with ⟨j,w⟩
      by_cases h : i=j
      · subst j
        rw [lookupRow,if_pos rfl]
        exact hs (i,w) (by simp)
      · rw [lookupRow,if_neg h]
        apply ih (fun p hp => hs p (by simp [hp]))
        obtain ⟨v,hv⟩ := hm
        exact ⟨v,(List.mem_cons.mp hv).resolve_left (fun e => h (congrArg Prod.fst e))⟩

private theorem search_sound (a : Fin 6) (f : Fin 6 → Word) (hc : Coherent f)
    (ht : ∀ i, i≠a → f i ∈ words)
    (left : List (Fin 6)) (seen : Rows)
    (hs : ∀ p ∈ seen, p.2=f p.1) (hnew : ∀ p ∈ seen, p.1 ∉ left)
    (cover : ∀ i, i≠a → i∈left ∨ ∃ v, (i,v) ∈ seen)
    (avoid : a ∉ left) (nd : left.Nodup)
    (cert : search a left seen = true) : f a ∈ words := by
  induction left generalizing seen with
  | nil =>
    have he : assembled a seen = f a := by
      rw [← pack_digit (f a)]
      unfold assembled
      apply congrArg pack
      funext j
      have hj := Fin.succAbove_ne a j
      have hh := (cover _ hj).resolve_left (by simp)
      rw [lookupRow_eq f _ seen hs hh, ← hc a (a.succAbove j) hj.symm,slot_succ]
    simpa only [search,he,List.contains_iff_mem] using cert
  | cons i is ih =>
    have hia : i≠a := by rintro rfl; simp at avoid
    have hall : (seen.all fun p => agrees i (f i) p.1 p.2) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      have hij : i≠p.1 := by rintro rfl; exact hnew p hp (by simp)
      simp only [agrees,hs p hp, decide_eq_true_eq]
      exact hc _ _ hij
    have hsub := List.all_eq_true.mp cert (f i) (ht i hia)
    simp only [hall,Bool.not_true,Bool.false_or] at hsub
    apply ih ((i,f i)::seen) _ _ _ _ (List.nodup_cons.mp nd).2 hsub
    · intro p hp
      rcases List.mem_cons.mp hp with he | he
      · subst p; rfl
      · exact hs p he
    · intro p hp
      rcases List.mem_cons.mp hp with he | he
      · subst p; exact (List.nodup_cons.mp nd).1
      · exact fun h => hnew p he (List.mem_cons_of_mem i h)
    · intro j hj
      rcases cover j hj with hm | ⟨v,hv⟩
      · rcases List.mem_cons.mp hm with e | e
        · subst j; exact Or.inr ⟨f i,by simp⟩
        · exact Or.inl e
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv⟩
    · exact fun h => avoid (List.mem_cons_of_mem i h)

def others (a : Fin 6) : List (Fin 6) := (List.finRange 5).map a.succAbove

private theorem others_correct (a : Fin 6) :
    (a ∉ others a) ∧ (others a).Nodup ∧ ∀ i, i≠a → i ∈ others a := by decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_table (a : Fin 6) : search a (others a) [] = true := by
  fin_cases a <;> decide

theorem sixth_word_forced (f : Fin 6 → Word) (a : Fin 6) (hc : Coherent f)
    (ht : ∀ i, i ≠ a → f i ∈ words) : f a ∈ words := by
  have h := others_correct a
  exact search_sound a f hc ht (others a) [] (by simp) (by simp)
    (fun i hi => Or.inl (h.2.2 i hi)) h.1 h.2.1 (checked_table a)

end QuartetSoundness.Cyclic
