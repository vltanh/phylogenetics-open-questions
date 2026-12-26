module
public import AlignmentScores.Topology

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

section
variable {n r : ℕ} (f : Column n r)

lemma site_le (t : Tree n) (x : Fin r) : siteParsimony t f ≤ pare f t x :=
  Nat.sInf_le (show pare f t x ∈ {m | ∃ state, m = pare f t state} from ⟨x,rfl⟩)

lemma site_eq (t : Tree n) (x : Fin r) : ∃ y, siteParsimony t f = pare f t y :=
  Nat.sInf_mem (show {m | ∃ state, m = pare f t state}.Nonempty from ⟨_,x,rfl⟩)

lemma fork_eq (l u : Tree n) (x : Fin r) :
    ∃ a b, pare f (l.fork u) x = pare f l a + (if a = x then 0 else 1) +
      (pare f u b + (if b = x then 0 else 1)) := by
  have choose (t : Tree n) :
      ∃ y, sInf {m | ∃ z, m = pare f t z + (if z = x then 0 else 1)} =
        pare f t y + (if y = x then 0 else 1) :=
    Nat.sInf_mem (show {m | ∃ z, m = pare f t z + (if z = x then 0 else 1)}.Nonempty
      from ⟨_,x,rfl⟩)
  obtain ⟨a,ha⟩ := choose l
  obtain ⟨b,hb⟩ := choose u
  exact ⟨a,b,by rw [pare,ha,hb]⟩

lemma fork_le (l u : Tree n) (x a b : Fin r) :
    pare f (l.fork u) x ≤ pare f l a + (if a = x then 0 else 1) +
      (pare f u b + (if b = x then 0 else 1)) := by
  rw [pare]
  exact Nat.add_le_add (Nat.sInf_le ⟨a,rfl⟩) (Nat.sInf_le ⟨b,rfl⟩)

lemma neutral_pare (t : Tree n) (x : Fin r)
    (h : ∀ i ∈ t.leaves, f i = none ∨ f i = some x) : pare f t x = 0 := by
  induction t with
  | leaf i => simp [pare,h i (by simp [Tree.leaves])]
  | fork l u hl hu =>
    have a := fork_le f l u x x x
    rw [hl (fun i hi => h i (List.mem_append_left _ hi)),
      hu (fun i hi => h i (List.mem_append_right _ hi))] at a
    simpa using a

private def colors (t : Tree n) :=
  univ.filter (fun x => ∃ i ∈ t.leaves, f i = some x)

private lemma color_count (t : Tree n) (x : Fin r) :
    (insert x (colors f t)).card ≤ pare f t x + 1 := by
  induction t generalizing x with
  | leaf i =>
    cases v : f i with
    | none => simp [colors,Tree.leaves,pare,v]
    | some y =>
      have eq : colors f (.leaf i) = {y} := by
        ext a
        simp [colors,Tree.leaves,v,eq_comm]
      rw [eq,pare]
      by_cases a : y = x
      · simp [a]
      · have npos := i.isLt
        have := card_insert_le x ({y} : Finset (Fin r))
        simp only [card_singleton] at this
        simp only [v,reduceCtorEq,Option.some.injEq,false_or,ite_eq_right a]
        omega
  | fork l u hl hu =>
    obtain ⟨a,b,c⟩ := fork_eq f l u x
    have aux (t : Tree n) (y : Fin r)
        (h : (insert y (colors f t)).card ≤ pare f t y + 1) :
        (insert x (colors f t)).card ≤ pare f t y + (if y = x then 0 else 1) + 1 := by
      split
      · rename_i eq; simpa [eq] using h
      · exact (card_insert_le _ _).trans
          (Nat.add_le_add_right ((card_le_card (subset_insert y _)).trans h) _)
    have eq : colors f (l.fork u) = colors f l ∪ colors f u := by
      ext i
      simp [colors,Tree.leaves,or_and_right,exists_or]
    have join : insert x (colors f l ∪ colors f u) =
        (insert x (colors f l)) ∪ (insert x (colors f u)) := by ext; simp
    have positive : 0 < ((insert x (colors f l)) ∩ (insert x (colors f u))).card :=
      card_pos.mpr ⟨x,by simp⟩
    have eqc := card_union_add_card_inter (insert x (colors f l)) (insert x (colors f u))
    have left := aux l a (hl a)
    have right := aux u b (hu b)
    rw [eq,join,c]
    omega

lemma observed_cost (t : Tree n) (ht : t.valid) : observedLower f ≤ siteParsimony t f := by
  cases r with
  | zero => simp [observedLower]
  | succ r =>
    obtain ⟨x,hx⟩ := site_eq f t 0
    have a := (card_le_card (subset_insert x _)).trans (color_count f t x)
    have eq : observedLower f = (colors f t).card - 1 := by
      simp [observedLower,colors,ht.2]
    rw [eq,hx]
    omega
end

theorem constant_parsimony {n r : ℕ} (t : Tree n) (_ht : t.valid)
    (f : Column n r) (x : Fin r) (hf : ∀ i, f i = none ∨ f i = some x) :
    siteParsimony t f = 0 := by
  have h := site_le f t x
  rw [neutral_pare f t x (fun i _ => hf i)] at h
  exact Nat.eq_zero_of_le_zero h

end AlignmentScoresProof
