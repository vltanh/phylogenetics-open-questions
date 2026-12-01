import LassoMinors.Connectivity

namespace LassoMinors
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

theorem model_union_subset {S : Finset α} {k : ℕ} (M : CliqueModel G S k) :
    Union M.part ⊆ S := by
  intro a ha
  obtain ⟨i, hi⟩ := mem_union.mp ha
  exact M.subset i hi

def enlargedParts {k : ℕ} (B : Fin k → Finset α) (i : Fin k) (y : α)
    (j : Fin k) : Finset α := if j = i then insert y (B j) else B j

theorem part_subset_enlarged {k : ℕ} (B : Fin k → Finset α) (i j : Fin k) (y : α) :
    B j ⊆ enlargedParts B i y j := by
  intro a ha
  simp only [enlargedParts]
  split_ifs
  · exact Finset.mem_insert_of_mem ha
  · exact ha

theorem enlarged_union {k : ℕ} (B : Fin k → Finset α) (i : Fin k) (y : α) :
    Union (enlargedParts B i y) = insert y (Union B) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨j, hj⟩ := mem_union.mp ha
    by_cases hji : j = i
    · have hj' : a = y ∨ a ∈ B j := by simpa [enlargedParts, hji] using hj
      rcases hj' with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (mem_union.mpr ⟨j, h⟩))
    · have hj' : a ∈ B j := by simpa [enlargedParts, hji] using hj
      exact Finset.mem_insert.mpr (Or.inr (mem_union.mpr ⟨j, hj'⟩))
  · intro ha
    rcases Finset.mem_insert.mp ha with h | h
    · subst a
      exact mem_union.mpr ⟨i, by simp [enlargedParts]⟩
    · obtain ⟨j, hj⟩ := mem_union.mp h
      exact mem_union.mpr ⟨j, part_subset_enlarged B i j y hj⟩

/-- Absorb an unused vertex into the branch set containing an adjacent vertex. -/
noncomputable def enlargeModel {S : Finset α} {k : ℕ} (M : CliqueModel G S k)
    (i : Fin k) {x y : α} (hx : x ∈ M.part i) (hyS : y ∈ S)
    (hy : y ∉ Union M.part) (hxy : G.Adj x y) : CliqueModel G S k := by
  classical
  have hyall : ∀ j, y ∉ M.part j := by
    intro j hj
    exact hy (mem_union.mpr ⟨j, hj⟩)
  refine ⟨enlargedParts M.part i y, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · simpa [enlargedParts, hji] using
        (Finset.insert_subset_iff.mpr ⟨hyS, M.subset j⟩)
    · simpa [enlargedParts, hji] using M.subset j
  · intro j
    by_cases hji : j = i
    · subst j
      simpa [enlargedParts] using connected_insert (M.connected i) hx (hyall i) hxy
    · simpa [enlargedParts, hji] using M.connected j
  · intro p q hpq
    by_cases hp : p = i <;> by_cases hq : q = i
    · exact (hpq (hp.trans hq.symm)).elim
    · simpa [enlargedParts, hp, hq, Finset.disjoint_insert_left, hyall] using
        M.disjoint p q hpq
    · simpa [enlargedParts, hp, hq, Finset.disjoint_insert_right, hyall] using
        M.disjoint p q hpq
    · simpa [enlargedParts, hp, hq] using M.disjoint p q hpq
  · intro p q hpq
    exact cross_mono (part_subset_enlarged M.part i p y)
      (part_subset_enlarged M.part i q y) (M.adjacent p q hpq)

theorem enlargeModel_union {S : Finset α} {k : ℕ} (M : CliqueModel G S k)
    (i : Fin k) {x y : α} (hx : x ∈ M.part i) (hyS : y ∈ S)
    (hy : y ∉ Union M.part) (hxy : G.Adj x y) :
    Union (enlargeModel M i hx hyS hy hxy).part = insert y (Union M.part) := by
  exact enlarged_union M.part i y

/-- Complete branch sets without increasing their number or changing the graph. -/
theorem complete_model_aux (n : ℕ) {S : Finset α} {k : ℕ}
    (hS : Connected G S) (hk : 0 < k) :
    ∀ M : CliqueModel G S k, S.card ≤ (Union M.part).card + n →
      ∃ N : CliqueModel G S k, Covers N := by
  classical
  induction n with
  | zero =>
      intro M hm
      exact ⟨M, Finset.eq_of_subset_of_card_le (model_union_subset M) (by omega)⟩
  | succ n ih =>
      intro M hm
      by_cases hcover : Union M.part = S
      · exact ⟨M, hcover⟩
      have hU := connected_union hk M.part M.connected M.adjacent
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        hS.2 (Union M.part) (model_union_subset M) hU.1 hcover
      obtain ⟨i, hxi⟩ := mem_union.mp hx
      have hyS := (Finset.mem_sdiff.mp hy).1
      have hyU := (Finset.mem_sdiff.mp hy).2
      let N := enlargeModel M i hxi hyS hyU hxy
      apply ih N
      have heq : Union N.part = insert y (Union M.part) :=
        enlargeModel_union M i hxi hyS hyU hxy
      rw [heq, Finset.card_insert_of_notMem hyU]
      omega

theorem complete_model {S : Finset α} {k : ℕ} (hS : Connected G S)
    (hk : 0 < k) (M : CliqueModel G S k) :
    ∃ N : CliqueModel G S k, Covers N :=
  complete_model_aux S.card hS hk M (by omega)

noncomputable def RootedLasso.toTree {S : Finset α} {k : ℕ}
    (T : RootedLasso G S k) : LassoTree G S :=
  T.cover ▸ LassoTree.node T.arity T.part T.child T.disjoint T.adjacent

def RootedLasso.toModel {S : Finset α} {k : ℕ}
    (T : RootedLasso G S k) : CliqueModel G S k where
  part := T.part
  subset i := by
    intro a ha
    have hm : a ∈ Union T.part := part_subset_union T.part i ha
    simpa only [T.cover] using hm
  connected i := tree_connected (T.child i)
  disjoint := T.disjoint
  adjacent := T.adjacent

noncomputable def CliqueModel.toRoot {S : Finset α} {k : ℕ}
    (M : CliqueModel G S k) (hk : 2 ≤ k) (hc : Covers M) :
    RootedLasso G S k where
  arity := hk
  part := M.part
  child i := Classical.choice ((tree_exists_iff_connected (M.part i)).mpr (M.connected i))
  cover := hc
  disjoint := M.disjoint
  adjacent := M.adjacent

/-- Exact prescribed-root-degree characterization, uniformly over finite graphs. -/
theorem root_degree_iff_clique_model {S : Finset α} {k : ℕ}
    (hS : Connected G S) (hk : 2 ≤ k) :
    Nonempty (RootedLasso G S k) ↔ Nonempty (CliqueModel G S k) := by
  constructor
  · rintro ⟨T⟩
    exact ⟨T.toModel⟩
  · rintro ⟨M⟩
    obtain ⟨N, hN⟩ := complete_model hS (by omega) M
    exact ⟨N.toRoot hk hN⟩

theorem root_spectrum_eq_minor_spectrum {S : Finset α} (hS : Connected G S) :
    RootSpectrum G S = MinorSpectrum G S := by
  ext k
  simp only [RootSpectrum, MinorSpectrum, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hk, hT⟩
    exact ⟨hk, (root_degree_iff_clique_model hS hk).mp hT⟩
  · rintro ⟨hk, hM⟩
    exact ⟨hk, (root_degree_iff_clique_model hS hk).mpr hM⟩

def CliqueModel.restrict {S : Finset α} {k m : ℕ}
    (M : CliqueModel G S k) (hmk : m ≤ k) : CliqueModel G S m where
  part i := M.part ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩
  subset i := M.subset _
  connected i := M.connected _
  disjoint i j hij := M.disjoint _ _ (by
    intro h
    apply hij
    apply Fin.ext
    exact congrArg (fun x : Fin k => x.val) h)
  adjacent i j hij := M.adjacent _ _ (by
    intro h
    apply hij
    apply Fin.ext
    exact congrArg (fun x : Fin k => x.val) h)

theorem root_degree_downward_closed {S : Finset α} {k m : ℕ}
    (hS : Connected G S) (hm : 2 ≤ m) (hmk : m ≤ k)
    (hT : Nonempty (RootedLasso G S k)) : Nonempty (RootedLasso G S m) := by
  obtain ⟨T⟩ := hT
  apply (root_degree_iff_clique_model hS hm).mpr
  exact ⟨T.toModel.restrict hmk⟩

def CliqueModel.mono {A S : Finset α} {k : ℕ} (M : CliqueModel G A k)
    (hAS : A ⊆ S) : CliqueModel G S k where
  part := M.part
  subset i := Finset.Subset.trans (M.subset i) hAS
  connected := M.connected
  disjoint := M.disjoint
  adjacent := M.adjacent

/-- Any degree realizable in a cluster is realizable at the root on all taxa. -/
theorem local_root_can_move_to_global {A S : Finset α} {k : ℕ}
    (hS : Connected G S) (hAS : A ⊆ S) (hT : Nonempty (RootedLasso G A k)) :
    Nonempty (RootedLasso G S k) := by
  obtain ⟨T⟩ := hT
  apply (root_degree_iff_clique_model hS T.arity).mpr
  exact ⟨T.toModel.mono hAS⟩

/-- Choosing one vertex in each disjoint nonempty branch set bounds its order. -/
theorem CliqueModel.order_le_card {S : Finset α} {k : ℕ}
    (M : CliqueModel G S k) : k ≤ S.card := by
  classical
  let v : Fin k → α := fun i => Classical.choose (M.connected i).1
  have hv : ∀ i, v i ∈ M.part i := fun i => Classical.choose_spec (M.connected i).1
  let f : Fin k → {x // x ∈ S} := fun i => ⟨v i, M.subset i (hv i)⟩
  have hf : Function.Injective f := by
    intro i j h
    by_contra hij
    have heq : v i = v j := congrArg Subtype.val h
    have hj : v i ∈ M.part j := by rw [heq]; exact hv j
    exact Finset.disjoint_left.mp (M.disjoint i j hij) (hv i) hj
  simpa using Fintype.card_le_of_injective f hf

theorem hadwiger_spectrum_finite (S : Finset α) : (HadwigerSpectrum G S).Finite := by
  apply (Set.finite_Iic S.card).subset
  intro k hk
  obtain ⟨M⟩ := hk
  exact M.order_le_card

theorem root_spectrum_finite (S : Finset α) : (RootSpectrum G S).Finite := by
  apply (hadwiger_spectrum_finite (G := G) S).subset
  rintro k ⟨_, ⟨T⟩⟩
  exact ⟨T.toModel⟩

/-- A connected set of at least two leaves has a genuine internal root. -/
theorem root_spectrum_nonempty {S : Finset α} (hS : Connected G S)
    (hsize : 2 ≤ S.card) : (RootSpectrum G S).Nonempty := by
  obtain ⟨t⟩ := (tree_exists_iff_connected S).mpr hS
  cases t with
  | leaf a => simp at hsize
  | @node k hk B child disjoint adjacent =>
      exact ⟨k, hk, ⟨⟨hk, B, child, rfl, disjoint, adjacent⟩⟩⟩

/-- Removing orders zero and one does not change the attained maximum. -/
theorem maximum_root_degree_eq_hadwiger {S : Finset α} (hS : Connected G S)
    (hsize : 2 ≤ S.card) :
    sSup (RootSpectrum G S) = sSup (HadwigerSpectrum G S) := by
  have hR := root_spectrum_nonempty hS hsize
  have hRf := root_spectrum_finite (G := G) S
  have hHf := hadwiger_spectrum_finite (G := G) S
  have hH : (HadwigerSpectrum G S).Nonempty := by
    obtain ⟨k, _, ⟨T⟩⟩ := hR
    exact ⟨k, ⟨T.toModel⟩⟩
  apply le_antisymm
  · apply csSup_le hR
    rintro k ⟨_, ⟨T⟩⟩
    exact le_csSup hHf.bddAbove (show k ∈ HadwigerSpectrum G S from ⟨T.toModel⟩)
  · apply csSup_le hH
    intro k hk
    by_cases hk2 : 2 ≤ k
    · exact le_csSup hRf.bddAbove
        (show k ∈ RootSpectrum G S from
          ⟨hk2, (root_degree_iff_clique_model hS hk2).mpr hk⟩)
    · obtain ⟨m, hm⟩ := hR
      have hkm : k ≤ m := by have := hm.1; omega
      exact hkm.trans (le_csSup hRf.bddAbove hm)

/-- The complete root-degree spectrum is the integer interval ending at Hadwiger's number. -/
theorem root_spectrum_eq_interval {S : Finset α} (hS : Connected G S)
    (hsize : 2 ≤ S.card) :
    RootSpectrum G S = Set.Icc 2 (sSup (HadwigerSpectrum G S)) := by
  have hR := root_spectrum_nonempty hS hsize
  have hRf := root_spectrum_finite (G := G) S
  have hmax := hR.csSup_mem hRf
  rw [maximum_root_degree_eq_hadwiger hS hsize] at hmax
  ext k
  constructor
  · rintro ⟨hk, ⟨T⟩⟩
    exact ⟨hk, le_csSup (hadwiger_spectrum_finite (G := G) S).bddAbove
      (show k ∈ HadwigerSpectrum G S from ⟨T.toModel⟩)⟩
  · rintro ⟨hk, hkm⟩
    exact ⟨hk, root_degree_downward_closed hS hk hkm hmax.2⟩

end LassoMinors
