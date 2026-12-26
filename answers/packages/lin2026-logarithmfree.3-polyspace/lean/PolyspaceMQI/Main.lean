import PolyspaceMQI.Defs

open scoped BigOperators
namespace PolyspaceMQI

private theorem balanced_below {α : Type*} [DecidableEq α] (tree : RTree α)
    (hunique : tree.unique) (m : ℕ) (hm : 4 ≤ m)
    (hlarge : 2 * m < 3 * tree.labels.card) :
    ∃ D, tree.clade D ∧ m ≤ 3 * D.card ∧ 3 * D.card ≤ 2 * m := by
  induction tree with
  | leaf a => simp [RTree.labels] at hlarge; omega
  | fork a b ai bi =>
      obtain ⟨ha, hb, hab⟩ := hunique
      have hcard : (RTree.fork a b).labels.card = a.labels.card + b.labels.card :=
        Finset.card_union_of_disjoint hab
      by_cases alarge : 2 * m < 3 * a.labels.card
      · obtain ⟨D, hD, hl, hr⟩ := ai ha alarge
        exact ⟨D, Or.inr (Or.inl hD), hl, hr⟩
      by_cases blarge : 2 * m < 3 * b.labels.card
      · obtain ⟨D, hD, hl, hr⟩ := bi hb blarge
        exact ⟨D, Or.inr (Or.inr hD), hl, hr⟩
      have own_clade (T : RTree α) : T.clade T.labels := by
        cases T <;> simp [RTree.clade, RTree.labels]
      by_cases hac : m ≤ 3 * a.labels.card
      · exact ⟨a.labels, Or.inr (Or.inl (own_clade a)), hac, by omega⟩
      · exact ⟨b.labels, Or.inr (Or.inr (own_clade b)), by omega, by omega⟩

theorem balanced_clade {α : Type*} [DecidableEq α] (tree : RTree α)
    (hunique : tree.unique) (hsize : 4 ≤ tree.labels.card) :
    ∃ D, tree.clade D ∧ tree.labels.card ≤ 3 * D.card ∧
      3 * D.card ≤ 2 * tree.labels.card := by
  exact balanced_below tree hunique _ hsize (by omega)

theorem covered_clade_union {α : Type*} [DecidableEq α] {t : ℕ}
    (classes : Fin t → Finset α) (D : Finset α)
    (hcovered : D ⊆ Finset.univ.biUnion classes) :
    Finset.univ.biUnion (fun i => D ∩ classes i) = D := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · rintro ⟨i, ha, _⟩
    exact ha
  · intro ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcovered ha)
    exact ⟨i, ha, hi⟩

theorem graft_restriction {α : Type*} [DecidableEq α] (outside inside : RTree α)
    (x : α) (retained : Finset α) (_fresh : x ∉ inside.labels) :
    (outside.graft x inside).restrict retained =
      match inside.restrict retained with
      | none => outside.restrict (retained.erase x)
      | some inner => (outside.restrict (insert x retained)).map (fun outer => outer.graft x inner) := by
  induction outside with
  | leaf a =>
      by_cases ha : a = x
      · subst a
        cases hi : inside.restrict retained <;>
          simp [RTree.graft, RTree.restrict, hi]
      · cases hi : inside.restrict retained <;>
          simp [RTree.graft, RTree.restrict, Finset.mem_erase, Finset.mem_insert, ha]
  | fork a b ai bi =>
      simp only [RTree.graft, RTree.restrict, ai, bi]
      split
      · rfl
      · cases a.restrict (insert x retained) <;>
          cases b.restrict (insert x retained) <;>
          rfl

private theorem expand_graft {α β : Type*} [DecidableEq α] [DecidableEq β]
    (outside inside : RTree α) (x : α) (pieces : α → Finset β) :
    expand pieces (outside.graft x inside).labels =
      expand (fun a => if a = x then expand pieces inside.labels else pieces a)
        outside.labels := by
  induction outside with
  | leaf a => by_cases ha : a = x <;> simp [RTree.graft, RTree.labels, expand, ha]
  | fork a b ai bi =>
      simp only [RTree.graft, RTree.labels, expand, Finset.union_biUnion] at *
      rw [ai, bi]

private theorem graft_away {α : Type*} [DecidableEq α]
    (outside inside : RTree α) (x : α) (hx : x ∉ outside.labels) :
    outside.graft x inside = outside := by
  induction outside with
  | leaf a =>
      have hne : a ≠ x := fun h => hx (Finset.mem_singleton.mpr h.symm)
      simp [RTree.graft, hne]
  | fork a b ai bi =>
      simp only [RTree.labels, Finset.mem_union, not_or] at hx
      simp [RTree.graft, ai hx.1, bi hx.2]

private theorem score_same_pieces {α β : Type*} [DecidableEq α] [DecidableEq β]
    (tree : RTree α) (p q : α → Finset β) (charge : Finset β → Finset β → ℕ)
    (h : ∀ a ∈ tree.labels, p a = q a) :
    tree.score p charge = tree.score q charge := by
  induction tree with
  | leaf => rfl
  | fork a b ai bi =>
      have ha : ∀ v ∈ a.labels, p v = q v :=
        fun v hv => h v (Finset.mem_union_left _ hv)
      have hb : ∀ v ∈ b.labels, p v = q v :=
        fun v hv => h v (Finset.mem_union_right _ hv)
      have ea : expand p a.labels = expand q a.labels :=
        Finset.biUnion_congr rfl ha
      have eb : expand p b.labels = expand q b.labels :=
        Finset.biUnion_congr rfl hb
      simp only [RTree.score, ai ha, bi hb, ea, eb]

theorem graft_score {α β : Type*} [DecidableEq α] [DecidableEq β]
    (outside inside : RTree α) (x : α) (pieces : α → Finset β)
    (charge : Finset β → Finset β → ℕ) (hout : outside.unique) (hx : x ∈ outside.labels) :
    (outside.graft x inside).score pieces charge =
      outside.score (fun a => if a = x then expand pieces inside.labels else pieces a) charge +
      inside.score pieces charge := by
  induction outside with
  | leaf a =>
      have hax : a = x := (Finset.mem_singleton.mp hx).symm
      simp [RTree.graft, RTree.score, hax]
  | fork a b ai bi =>
      obtain ⟨ha, hb, disjoint⟩ := hout
      simp only [RTree.labels, Finset.mem_union] at hx
      simp only [RTree.graft, RTree.score, expand_graft]
      rcases hx with hl | hr
      · have hright : x ∉ b.labels := fun hn => Finset.disjoint_left.1 disjoint hl hn
        rw [ai ha hl, graft_away b inside x hright]
        rw [score_same_pieces b pieces (fun a => if a = x then expand pieces inside.labels else pieces a) charge (by
          intro i hi
          have hn : i ≠ x := fun eq => hright (eq ▸ hi)
          simp [hn])]
        omega
      · have hleft : x ∉ a.labels := fun hn => Finset.disjoint_left.1 disjoint hn hr
        rw [bi hb hr, graft_away a inside x hleft]
        rw [score_same_pieces a pieces (fun a => if a = x then expand pieces inside.labels else pieces a) charge (by
          intro i hi
          have hn : i ≠ x := fun eq => hleft (eq ▸ hi)
          simp [hn])]
        omega

theorem placeholder_memberships {α : Type*} [DecidableEq α] {t : ℕ}
    (M P : Finset α) (classes : Fin t → Finset α)
    (hP : P ⊆ M) (hsub : ∀ i, classes i ⊆ M)
    (hclass : ∀ a ∈ M \ P, ∀ i j, a ∈ classes i → a ∈ classes j → i = j) :
    (∑ i : Fin t, (classes i).card) ≤ M.card + t * P.card := by
  classical
  calc
    (∑ i : Fin t, (classes i).card) =
        ∑ i : Fin t, ∑ a ∈ M, if a ∈ classes i then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      ext a
      exact ⟨fun h => Finset.mem_filter.mpr ⟨hsub i h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
    _ = ∑ a ∈ M, ∑ i : Fin t, if a ∈ classes i then (1 : ℕ) else 0 := Finset.sum_comm
    _ ≤ ∑ a ∈ M, (1 + if a ∈ P then t else 0) := by
      refine Finset.sum_le_sum fun a ha => ?_
      by_cases hp : a ∈ P
      · simp only [hp, ite_true]
        have hle : (∑ i : Fin t, if a ∈ classes i then (1 : ℕ) else 0) ≤
            ∑ _i : Fin t, (1 : ℕ) := Finset.sum_le_sum (fun i _ => by split <;> omega)
        simpa using hle.trans (Nat.le_add_left _ _)
      · simp only [hp, ite_false, add_zero]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc : (Finset.univ.filter (fun i => a ∈ classes i)).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro i hi j hj
          exact hclass a (Finset.mem_sdiff.mpr ⟨ha, hp⟩)
            i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        exact_mod_cast hc
    _ = M.card + t * P.card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
      have he : M.filter (· ∈ P) = P := by
        ext a
        exact ⟨fun ha => (Finset.mem_filter.mp ha).2, fun ha => Finset.mem_filter.mpr ⟨hP ha, ha⟩⟩
      rw [he]
      simp [Nat.mul_comm]

theorem squared_log_bound (x : ℝ) (hx : 0 < x) :
    Real.log (1 + x) ^ 2 ≤ 64 * Real.rpow x (1 / 4 : ℝ) := by
  have hlarge : 0 < (1 + x : ℝ) := by positivity
  have hp : 0 < (1 + x) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hlarge _
  have hlog := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hlarge] at hlog
  have hsub := Real.rpow_add_le_add_rpow zero_le_one hx.le
    (show (0 : ℝ) ≤ 1 / 8 by norm_num) (show (1 / 8 : ℝ) ≤ 1 by norm_num)
  rw [Real.one_rpow] at hsub
  have hb : Real.log (1 + x) ≤ 8 * x ^ (1 / 8 : ℝ) := by linarith
  have hnonneg : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  calc
    Real.log (1 + x) ^ 2 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hnonneg hb 2
    _ = 64 * Real.rpow x (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      norm_num [Real.rpow_eq_pow]

theorem anchored_entropy (n t h k : ℝ) (hn : 0 < n) (ht : 0 < t) (hk : 0 < k)
    (hcolors : t ≤ 2 * h) (hbudget : n * h ^ 3 ≤ 32 * k) :
    t * Real.log (1 + n / t) ^ 2 ≤ 256 * Real.rpow k (1 / 4 : ℝ) := by
  have hpos : 0 < n / t := div_pos hn ht
  have hh : 0 < h := by linarith
  have hb : n * t ^ 3 ≤ 256 * k := by
    have ht3 := pow_le_pow_left₀ ht.le hcolors 3
    nlinarith [mul_le_mul_of_nonneg_left ht3 hn.le]
  have hroot := Real.rpow_le_rpow (by positivity) hb
    (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hfactor : t * (n / t) ^ (1 / 4 : ℝ) =
      (n * t ^ 3) ^ (1 / 4 : ℝ) := by
    rw [Real.div_rpow hn.le ht.le, Real.mul_rpow hn.le (by positivity),
      ← Real.rpow_natCast_mul ht.le]
    push_cast
    have htq : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht _
    field_simp
    rw [← Real.rpow_add ht]
    norm_num
  have hconst : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
    rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  calc
    t * Real.log (1 + n / t) ^ 2 ≤ t * (64 * (n / t) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (squared_log_bound (n / t) hpos) ht.le
    _ = 64 * (n * t ^ 3) ^ (1 / 4 : ℝ) := by rw [← mul_assoc, mul_comm t, mul_assoc, hfactor]
    _ ≤ 64 * (256 * k) ^ (1 / 4 : ℝ) := by gcongr
    _ = 256 * Real.rpow k (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 256) hk.le, hconst]
      rw [Real.rpow_eq_pow]
      ring

end PolyspaceMQI
