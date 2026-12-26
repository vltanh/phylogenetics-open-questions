module
public import B1Count.Heights

@[expose] public noncomputable section
namespace B1Count

def Tree.encode : Tree → Shape
  | .leaf => B1Count.leaf
  | .fork l r => graft [l.encode,r.encode]

theorem Tree.encode_size (t : Tree) : t.encode.leaves=t.size := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [Tree.encode,graft,hl,hr,Tree.size]

theorem Tree.encode_top (t : Tree) : t.encode.top=t.height := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [Tree.encode,graft,hl,hr,Tree.height,Nat.add_comm,add_assoc]

theorem Tree.encode_binary (t : Tree) : t.encode.binary=true := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [Tree.encode,graft,hl,hr]

theorem Tree.encode_B1 (t : Tree) : B1 t.encode=t.score := by
  have h (t : Tree) : t.encode.inclusive =
      (t.internalHeights.map (fun k : ℕ => (1:ℚ)/(k:ℚ))).sum := by
    induction t with
    | leaf => rfl
    | fork l r hl hr =>
      simp [Tree.encode,graft,Tree.internalHeights_fork,List.sum_append,
        hl,hr,Tree.encode_top,Tree.height,Nat.add_comm,add_assoc]
  simp only [B1,Tree.score, h t, Tree.encode_top]

private theorem min_split_iff {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    min a b ∈ splits (a+b) ↔ allowed (a+b) (min a b) (max a b) := by
  classical
  have he : a+b-min a b = max a b := by omega
  have hmin : min a b ∈ Finset.Icc 1 ((a+b)/2) :=
    Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [splits,Finset.mem_filter,he]
  exact ⟨And.right, fun h => ⟨hmin,h⟩⟩

theorem Tree.encode_grammar (t : Tree) : t.encode.conforms=true ↔ grammar t := by
  induction t with
  | leaf => simp [Tree.encode,B1Count.leaf,grammar]
  | fork l r hl hr =>
    have ha := l.size_pos
    have hb := r.size_pos
    simp [Tree.encode,graft,Tree.encode_size,hl,hr,grammar,min_split_iff ha hb]
    tauto

theorem Tree.encoded_mem (t : Tree) (fuel : ℕ) (hf : t.size≤fuel) :
    t.encode ∈ shapesAt fuel t.size := by
  classical
  induction t generalizing fuel with
  | leaf =>
    cases fuel <;> simp [Tree.size,Tree.encode,shapesAt]
  | fork l r ihL ihR =>
    have ha := l.size_pos
    have hb := r.size_pos
    let n := l.size+r.size
    have h₂ : 2≤n := by dsimp [n]; omega
    change n≤fuel at hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      change graft [l.encode,r.encode] ∈ shapesAt (fuel+1) n
      rw [shapesAt, dite_eq_right (by omega : n≠1)]
      apply Finset.mem_biUnion.mpr
      refine ⟨2,Finset.mem_Icc.mpr ⟨le_rfl,h₂⟩,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
      · apply Finset.mem_image.mpr
        refine ⟨![l.encode,r.encode], ?_, rfl⟩
        apply Fintype.mem_piFinset.mpr
        intro i
        have hpL : l.encode ∈ (Finset.Ico 1 n).biUnion (shapesAt fuel) :=
          Finset.mem_biUnion.mpr ⟨l.size,Finset.mem_Ico.mpr ⟨by omega, by dsimp [n]; omega⟩,
            ihL fuel (by dsimp [n] at hf; omega)⟩
        have hpR : r.encode ∈ (Finset.Ico 1 n).biUnion (shapesAt fuel) :=
          Finset.mem_biUnion.mpr ⟨r.size,Finset.mem_Ico.mpr ⟨by omega, by dsimp [n]; omega⟩,
            ihR fuel (by dsimp [n] at hf; omega)⟩
        fin_cases i
        · exact hpL
        · exact hpR
      · exact (Tree.fork l r).encode_size

/-- The height-profile construction gives a real shape in the original census
with the stated score at every positive leaf count. -/
theorem value_attained_by_grammar_shape (n : ℕ) (hn : 1≤n) :
    ∃ t ∈ shapes n, t.binary=true ∧ t.conforms=true ∧ B1 t=maximum n := by
  obtain ⟨t,hs,hg⟩ := grammar_exists n hn
  have hm : t.encode ∈ shapes n := by
    unfold shapes
    simpa only [hs] using t.encoded_mem t.size le_rfl
  refine ⟨t.encode,hm,t.encode_binary,(t.encode_grammar).mpr hg,?_⟩
  rw [t.encode_B1,grammar_value t hg,hs]

end B1Count
