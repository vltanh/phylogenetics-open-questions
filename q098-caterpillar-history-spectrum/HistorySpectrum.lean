module

public import Mathlib.Tactic

@[expose] public section

/-! Internal edges and coalescences of a two-or-more-leaf caterpillar are indexed
from cherry to root. A history is a weakly increasing assignment respecting
each descendant leaf. Species labels are 0,1 at the cherry, then 2,3,... . -/
namespace HistorySpectrum

abbrev Row (n : ℕ) := Fin (n+1)
abbrev Ceiling (n : ℕ) := Row n → Row n

/-- Species-tree edges available to each gene-tree coalescence. -/
def History (n : ℕ) (g : List ℕ) :=
  {h : Row n → Row n // Monotone h ∧
    ∀ i, ∀ x ∈ g.take (i.val+2), x ≤ (h i).val + 1}

def Inside {n : ℕ} (shape : Ceiling n) :=
  {μ : Ceiling n // Antitone μ ∧ ∀ i, μ i ≤ shape i}

def Staircase {n : ℕ} (shape : Ceiling n) : Prop :=
  Antitone shape ∧ ∀ i, (shape i).val + i.val ≤ n

/-- The prefix maximum starts at species leaf 1 or higher. -/
def Encodes {n : ℕ} (g : List ℕ) (shape : Ceiling n) : Prop :=
  ∀ i, (n+1-(shape i).val) ∈ g.take (i.val+2) ∧
    ∀ x ∈ g.take (i.val+2), x ≤ n+1-(shape i).val

/-- Reflection of edge ranks is the bijection between histories and subdiagrams. -/
def historyEquiv {n : ℕ} {g : List ℕ} {shape : Ceiling n} (enc : Encodes g shape) :
    History n g ≃ Inside shape where
  toFun h := ⟨fun i => (h.val i).rev, by
    constructor
    · intro i j hij
      exact Fin.rev_le_rev.mpr (h.property.1 hij)
    · intro i
      have lo := h.property.2 i _ (enc i).1
      have h₁ := (shape i).isLt
      have h₂ := (h.val i).isLt
      change (h.val i).rev.val ≤ (shape i).val
      rw [Fin.val_rev]
      omega⟩
  invFun μ := ⟨fun i => (μ.val i).rev, by
    constructor
    · intro i j hij
      exact Fin.rev_le_rev.mpr (μ.property.1 hij)
    · intro i x hx
      have le := (enc i).2 x hx
      have fit : (μ.val i).val ≤ (shape i).val := μ.property.2 i
      change x ≤ (μ.val i).rev.val + 1
      rw [Fin.val_rev]
      have := (shape i).isLt
      omega⟩
  left_inv h := by apply Subtype.ext; funext i; exact Fin.rev_rev _
  right_inv μ := by apply Subtype.ext; funext i; exact Fin.rev_rev _

private theorem prefix_nonempty {n : ℕ} {g : List ℕ} (perm : g.Perm (List.range (n+2)))
    (i : Row n) : ((g.take (i.val+2)).toFinset).Nonempty := by
  have gl := perm.length_eq
  simp only [List.length_range] at gl
  have len : (g.take (i.val+2)).length = i.val+2 := by simp [gl, Nat.min_eq_left (by omega : i.val+2 ≤ n+2)]
  simpa only [Finset.card_pos, List.toFinset_nonempty_iff] using
    (show (g.take (i.val+2)) ≠ [] from fun h => by simp [h] at len)

/-- Every gene-leaf order gives a Ferrers ceiling inside the staircase. -/
theorem has_staircase {n : ℕ} {g : List ℕ} (perm : g.Perm (List.range (n+2))) :
    ∃ shape : Ceiling n, Staircase shape ∧ Encodes g shape := by
  classical
  let P (i : Row n) := (g.take (i.val+2)).toFinset
  let M (i : Row n) := (P i).max' (prefix_nonempty perm i)
  have occurs (i) : M i ∈ g.take (i.val+2) := List.mem_toFinset.mp (Finset.max'_mem ..)
  have greatest (i) (x) (hx : x ∈ g.take (i.val+2)) : x ≤ M i :=
    Finset.le_max' _ _ (List.mem_toFinset.mpr hx)
  have gl : g.length = n+2 := by simpa using perm.length_eq
  have bound (i) : M i < n+2 := List.mem_range.mp (perm.mem_iff.mp (List.mem_of_mem_take (occurs i)))
  have len (i : Row n) : (P i).card = i.val+2 := by
    have nd : g.Nodup := perm.nodup_iff.mpr (List.nodup_range)
    rw [show (P i).card = (g.take (i.val+2)).length from List.toFinset_card_of_nodup nd.take]
    simp [gl, Nat.min_eq_left (by omega : i.val+2 ≤ n+2)]
  have enough (i) : i.val+1 ≤ M i := by
    have sub : P i ⊆ Finset.range (M i+1) := fun x hx =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (greatest i x (List.mem_toFinset.mp hx)))
    have := Finset.card_le_card sub
    rw [len,Finset.card_range] at this
    omega
  have inc : Monotone M := by
    intro i j hij
    apply greatest
    apply List.Sublist.subset _ (occurs i)
    apply List.IsPrefix.sublist
    exact List.take_isPrefix_take.mpr (Or.inl (Nat.add_le_add_right hij 2))
  let L : Ceiling n := fun i => ⟨n+1-M i, by have := enough i; omega⟩
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · intro i j hij
    exact Nat.sub_le_sub_left (inc hij) _
  · intro i
    have := enough i
    have := i.isLt
    change n+1-M i+i.val ≤ n
    omega
  · intro i
    have eq : n+1-(L i).val = M i := by dsimp [L]; have := bound i; omega
    simpa only [eq] using And.intro (occurs i) (greatest i)

/-- Every monotone ceiling inside the staircase is realized by a labelled
gene caterpillar. The construction starts with species taxon zero. -/
theorem realize_staircase {n : ℕ} {shape : Ceiling n} (valid : Staircase shape) :
    ∃ g : List ℕ, g.Perm (List.range (n+2)) ∧ Encodes g shape ∧ g.head? = some 0 := by
  classical
  let b (i : Row n) := n+1 - (shape i).val
  have inc : Monotone b := fun i j hij => Nat.sub_le_sub_left (valid.1 hij) _
  have room (i : Row n) : i.val+1 ≤ b i := by
    have := valid.2 i
    dsimp [b]
    omega
  have top (i : Row n) : b i ≤ n+1 := Nat.sub_le ..
  have grow (j : ℕ) (le : j ≤ n+1) :
      ∃ g : List ℕ, g.Nodup ∧ g.length = j+1 ∧ g.head? = some 0 ∧
        (∀ x ∈ g, x < n+2) ∧
        (∀ i : Row n, i.val < j → b i ∈ g.take (i.val+2) ∧
          ∀ x ∈ g.take (i.val+2), x ≤ b i) ∧
        (∀ i : Row n, j ≤ i.val → ∀ x ∈ g, x ≤ b i) := by
    induction j with
    | zero =>
      refine ⟨[0], by simp, rfl,rfl,by simp, ?_, ?_⟩
      · simp
      · simp
    | succ j ih =>
      obtain ⟨g,nd,len,head,all,prev,next⟩ := ih (by omega)
      let idx : Row n := ⟨j, by omega⟩
      have fresh : ∃ x ≤ b idx, x ∉ g := by
        by_contra! fail
        have sub : Finset.range (b idx + 1) ⊆ g.toFinset := fun x hx =>
          List.mem_toFinset.mpr (fail x (Nat.le_of_lt_succ (Finset.mem_range.mp hx)))
        have c := Finset.card_le_card sub
        rw [Finset.card_range,List.toFinset_card_of_nodup nd,len] at c
        have r := room idx
        change j+1 ≤ b idx at r
        omega
      have pick : ∃ x ≤ b idx, x ∉ g ∧ b idx ∈ g ++ [x] := by
        by_cases present : b idx ∈ g
        · obtain ⟨x,hx,xn⟩ := fresh
          exact ⟨x,hx,xn,List.mem_append_left _ present⟩
        · exact ⟨b idx,le_rfl,present,by simp⟩
      obtain ⟨x,hx,xn,hit⟩ := pick
      have len' : (g ++ [x]).length = j+2 := by simp [len]
      refine ⟨g ++ [x], by simpa [List.nodup_append,nd] using (show ∀ a ∈ g, a ≠ x from fun a ha eq => xn (eq ▸ ha)),len',?_,?_,?_,?_⟩
      · cases g <;> simp_all
      · intro z hz
        rcases List.mem_append.mp hz with old | new
        · exact all z old
        · have eq : z = x := by simpa using new
          have := top idx
          omega
      · intro i hi
        by_cases before : i.val < j
        · rw [List.take_append_of_le_length (by omega : i.val+2 ≤ g.length)]
          exact prev i before
        · have eq : i = idx := Fin.ext (by change i.val = j; omega)
          subst i
          rw [List.take_of_length_le (by change (g++[x]).length ≤ j+2; omega)]
          refine ⟨hit,?_⟩
          intro z hz
          rcases List.mem_append.mp hz with old | new
          · exact next idx (by rfl) z old
          · simpa only [List.mem_singleton.mp new] using hx
      · intro i hi z hz
        rcases List.mem_append.mp hz with old | new
        · exact next i (by omega) z old
        · rw [List.mem_singleton.mp new]
          exact hx.trans (inc (by change j ≤ i.val; omega))
  obtain ⟨g,nd,len,head,all,enc,_⟩ := grow (n+1) le_rfl
  have sub : g.toFinset ⊆ (List.range (n+2)).toFinset := fun x hx =>
    List.mem_toFinset.mpr (List.mem_range.mpr (all x (List.mem_toFinset.mp hx)))
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
    omega)
  exact ⟨g,List.perm_of_nodup_nodup_toFinset_eq nd List.nodup_range eq,fun i => enc i i.isLt,head⟩

/-- The exact spectrum on n+2 leaves, in both directions. -/
theorem fixed_order_iff (n t : ℕ) :
    (∃ g : List ℕ, g.Perm (List.range (n+2)) ∧ Nat.card (History n g) = t) ↔
    (∃ shape : Ceiling n, Staircase shape ∧ Nat.card (Inside shape) = t) := by
  constructor
  · rintro ⟨g,perm,card⟩
    obtain ⟨s,hs,enc⟩ := has_staircase perm
    exact ⟨s,hs,(Nat.card_congr (historyEquiv enc)).symm.trans card⟩
  · rintro ⟨s,hs,card⟩
    obtain ⟨g,hg,enc,_⟩ := realize_staircase hs
    exact ⟨g,hg,(Nat.card_congr (historyEquiv enc)).trans card⟩

/-- A one-row diagram gives the entire initial interval of counts. -/
def oneRow {n : ℕ} (a : Row n) : Ceiling n := fun i => if i = 0 then a else 0

theorem oneRow_staircase {n : ℕ} (a : Row n) : Staircase (oneRow a) := by
  constructor
  · intro i j hij
    by_cases hj : j = 0
    · have hi : i=0 := Fin.ext (by have := (show i.val ≤ j.val from hij); simp_all)
      simp [oneRow,hi,hj]
    · simp [oneRow,hj]
  · intro i
    by_cases hi : i = 0
    · simp [oneRow,hi,Nat.le_of_lt_succ a.isLt]
    · simp [oneRow,hi,Nat.le_of_lt_succ i.isLt]

def oneRowEquiv {n : ℕ} (a : Row n) : Inside (oneRow a) ≃ Fin (a.val+1) where
  toFun μ := ⟨(μ.val 0).val, Nat.lt_succ_of_le (by simpa [oneRow] using μ.property.2 0)⟩
  invFun j := ⟨oneRow ⟨j.val,lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.le_of_lt_succ a.isLt))⟩,
    (oneRow_staircase _).1, by
      intro i
      by_cases hi : i=0
      · subst i; simp only [oneRow,↓reduceIte]; exact (show j.val ≤ a.val from Nat.le_of_lt_succ j.isLt)
      · simp [oneRow,hi]⟩
  left_inv μ := by
    apply Subtype.ext
    funext i
    by_cases hi : i=0
    · subst i; rfl
    · change oneRow _ i = μ.val i
      have h := μ.property.2 i
      simp only [oneRow,ite_eq_right hi] at h ⊢
      exact (Fin.le_antisymm_iff.mpr ⟨h,Fin.zero_le _⟩).symm
  right_inv j := by apply Fin.ext; rfl

theorem initial_interval {n t : ℕ} (pos : 0 < t) (le : t ≤ n+1) :
    ∃ g : List ℕ, g.Perm (List.range (n+2)) ∧ Nat.card (History n g) = t := by
  let a : Row n := ⟨t-1,by omega⟩
  apply (fixed_order_iff n t).mpr
  refine ⟨oneRow a,oneRow_staircase a,?_⟩
  rw [Nat.card_congr (oneRowEquiv a),Nat.card_fin]
  dsimp [a]
  omega

/-- Allowing the number of leaves to vary gives exactly the positive integers. -/
theorem unrestricted_iff (t : ℕ) :
    (∃ (n : ℕ) (g : List ℕ), g.Perm (List.range (n+2)) ∧ Nat.card (History n g) = t) ↔ 0 < t := by
  constructor
  · rintro ⟨n,g,hg,rfl⟩
    obtain ⟨s,_,enc⟩ := has_staircase hg
    rw [Nat.card_congr (historyEquiv enc)]
    let _ : Finite (Inside s) := Subtype.finite
    have _ : Nonempty (Inside s) := ⟨⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => Fin.zero_le _⟩⟩
    exact Nat.card_pos
  · intro ht
    exact ⟨t-1, initial_interval ht (by omega)⟩

end HistorySpectrum
