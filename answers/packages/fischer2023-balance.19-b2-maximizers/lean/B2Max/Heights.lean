module

public import B2Max.Entropy

public noncomputable section
namespace B2Max

mutual
  private theorem deepest_path (b : Bool) : ∀ t, valid b t →
      ∃ ds : List ℕ, ds.length = height t ∧ (∀ d ∈ ds, 2 ≤ d) ∧ ds.prod ∈ denoms t
    | .leaf, _ => ⟨[], rfl, by simp, by simp [denoms]⟩
    | .node f, hv => by
      have hn : f ≠ .nil := by
        intro hf
        subst f
        have := hv.1
        simp [Forest.items] at this
      obtain ⟨ds, hl, hp, hd⟩ := deepest_forest b f hv.2.2 hn
      refine ⟨f.items.length :: ds, by simp [hl, height], ?_, ?_⟩
      · intro d hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hv.1
        · exact hp d hm
      · change f.items.length * ds.prod ∈ (denomsF f).map _
        exact List.mem_map_of_mem hd
  private theorem deepest_forest (b : Bool) : ∀ f, validF b f → f ≠ .nil →
      ∃ ds : List ℕ, ds.length = heightF f ∧ (∀ d ∈ ds, 2 ≤ d) ∧ ds.prod ∈ denomsF f
    | .nil, _, h => (h rfl).elim
    | .cons t f, hv, _ => by
      by_cases h : heightF f ≤ height t
      · obtain ⟨ds, hl, hp, hd⟩ := deepest_path b t hv.1
        exact ⟨ds, hl.trans (max_eq_left h).symm, hp, List.mem_append_left _ hd⟩
      · have hn : f ≠ .nil := by
          intro hf
          subst f
          exact h (Nat.zero_le _)
        obtain ⟨ds, hl, hp, hd⟩ := deepest_forest b f hv.2 hn
        exact ⟨ds, hl.trans (max_eq_right (le_of_not_ge h)).symm, hp,
          List.mem_append_right _ hd⟩
end

private theorem list_product_bounds (ds : List ℕ) (h : ∀ d ∈ ds, 2 ≤ d) :
    0 < ds.prod ∧ ds.length ≤ ds.prod.primeFactorsList.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    obtain ⟨hpos, hlen⟩ := ih (fun d' hd' => h d' (List.mem_cons_of_mem d hd'))
    have hp : 0 < d := by omega
    have hfac := (Nat.perm_primeFactorsList_mul hp.ne' hpos.ne').length_eq
    rw [List.length_append] at hfac
    have hsize : 0 < d.primeFactorsList.length :=
      List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil d).mpr (by omega))
    change 0 < d * ds.prod ∧ ds.length+1 ≤ (d * ds.prod).primeFactorsList.length
    exact ⟨Nat.mul_pos hp hpos, by omega⟩

private theorem repeat_tree_spec (t : Tree) (ht : valid false t) (hs : same t) (d : ℕ) :
    let f := Forest.repeatTree t d
    f.items.length = d ∧ (∀ u ∈ f.items, u = t) ∧ leavesF f = leaves t * d ∧
      validF false f ∧ sameF f ∧ (d ≠ 0 → heightF f = height t) := by
  induction d with
  | zero => simp [Forest.repeatTree, Forest.items, leavesF, validF, sameF]
  | succ d ih =>
    obtain ⟨hl, hm, hw, hv, hf, hh⟩ := ih
    simp only [Forest.repeatTree, Forest.items, List.length_cons, leavesF, validF, sameF, heightF]
    refine ⟨by rw [hl], ?_, ?_, ⟨ht,hv⟩, ⟨hs,hf⟩, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rfl
      · exact hm u hu
    · rw [hw, Nat.mul_succ, Nat.add_comm]
    · intro _
      cases d with
      | zero => simp [Forest.repeatTree, heightF]
      | succ d => rw [hh (by omega), max_self]

/-- Prescribing the degrees by level realizes their product and adds one
to the height for each degree. -/
theorem level_tree_spec (ds : List ℕ) (h : ∀ d ∈ ds, 2 ≤ d) :
    valid false (levelTree ds) ∧ same (levelTree ds) ∧
      leaves (levelTree ds) = ds.prod ∧ height (levelTree ds) = ds.length := by
  induction ds with
  | nil => exact ⟨trivial, trivial, rfl, rfl⟩
  | cons d ds ih =>
    have hd := h d (by simp)
    obtain ⟨hv, hs, hl, hh⟩ := ih (fun d' hd' => h d' (List.mem_cons_of_mem d hd'))
    let t := levelTree ds
    let f := Forest.repeatTree t d
    obtain ⟨hf, hm, hw, hvalid, hsame, hheight⟩ := repeat_tree_spec t hv hs d
    change valid false (.node f) ∧ same (.node f) ∧ leavesF f = d*ds.prod ∧
      heightF f + 1 = ds.length + 1
    refine ⟨⟨hf ▸ hd, fun he => Bool.noConfusion he, hvalid⟩, ⟨?_, hsame⟩, ?_, ?_⟩
    · intro u hu
      rw [hm u hu, hf, hw]
    · rw [hw, Nat.mul_comm]
      exact congrArg (d * ·) hl
    · rw [hheight (by omega), hh]

private theorem grouped_factors (n H : ℕ) (hn : 1 < n) (hmin : 1 ≤ H)
    (hmax : H ≤ n.primeFactorsList.length) :
    ∃ ds : List ℕ, ds.length = H ∧ (∀ d ∈ ds, 2 ≤ d) ∧ ds.prod = n := by
  let ps := n.primeFactorsList
  let front := ps.take (H-1)
  let suffix := ps.drop (H-1)
  have happ : front ++ suffix = ps := List.take_append_drop _ _
  have hlen : front.length = H-1 := by simp [front, ps, min_eq_left (by omega : H-1 ≤ n.primeFactorsList.length)]
  have htail : suffix ≠ [] := by
    have he := congrArg List.length happ
    simp only [List.length_append, hlen] at he
    intro hnil
    rw [hnil, List.length_nil, Nat.add_zero] at he
    dsimp [ps] at he
    omega
  have hp : ∀ d ∈ front ++ suffix, 2 ≤ d := by
    rw [happ]
    exact fun d hd => (Nat.prime_of_mem_primeFactorsList hd).two_le
  have hs : 2 ≤ suffix.prod := by
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil htail
    have hd := hp d (List.mem_append_right front (by simp [hds]))
    have ht : ∀ d ∈ ds, 2 ≤ d := by
      intro a ha
      exact hp a (List.mem_append_right front (by simp [hds, ha]))
    rw [hds, List.prod_cons]
    exact hd.trans (Nat.le_mul_of_pos_right _ (list_product_bounds ds ht).1)
  refine ⟨front ++ [suffix.prod], ?_, ?_, ?_⟩
  · simp [hlen, Nat.sub_add_cancel hmin]
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hp d (List.mem_append_left _ hd)
    · have he : d = suffix.prod := by simpa using hd
      rwa [he]
  · rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← List.prod_append, happ]
    exact Nat.prod_primeFactorsList (by omega)

theorem height_support (n H : ℕ) (hn : 1 < n) :
    (∃ t, IsMax false n t ∧ height t = H) ↔ 1 ≤ H ∧ H ≤ n.primeFactorsList.length := by
  constructor
  · rintro ⟨t, ⟨hv, hl, hm⟩, hh⟩
    have hmax : IsMax false (leaves t) t := ⟨hv,rfl,fun u hu he => hm u hu (he.trans hl)⟩
    have hsame := (maximum_iff_same hv).mp hmax
    obtain ⟨ds, hlen, hdegrees, hm⟩ := deepest_path false t hv
    have hprod := (uniform_of_same t hsame (ds.prod) hm).trans hl
    have hbound := (list_product_bounds ds hdegrees).2
    rw [hprod, hlen, hh] at hbound
    refine ⟨?_,hbound⟩
    cases t with
    | leaf => exact (hn.ne hl).elim
    | node f => rw [← hh]; exact Nat.succ_pos _
  · rintro ⟨hmin,hmax⟩
    obtain ⟨ds, hl, hd, hp⟩ := grouped_factors n H hn hmin hmax
    obtain ⟨hv, hs, hleaf, hh⟩ := level_tree_spec ds hd
    have hm := (maximum_iff_same hv).mpr hs
    rw [hleaf, hp] at hm
    exact ⟨levelTree ds, hm, hh.trans hl⟩


private theorem encode_list_injective : Function.Injective encodeList := by
  intro as bs he
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => simp [encodeList] at he; omega
  | cons a as ih =>
    cases bs with
    | nil => simp [encodeList] at he
    | cons b bs =>
      simp only [encodeList, Nat.add_left_cancel_iff, Nat.pair_eq_pair] at he
      exact congrArg₂ List.cons he.1 (ih he.2)

private theorem height_zero_leaf (t : Tree) (h : height t = 0) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node f => simp [height] at h

private theorem code_zero_leaf (t : Tree) : code t = 0 ↔ t = .leaf := by
  cases t <;> simp [code] <;> omega

private theorem codes_zero_iff : ∀ f : Forest, (∀ a ∈ codeF f, a = 0) ↔ heightF f = 0
  | .nil => by simp [codeF, heightF]
  | .cons t f => by
    simp only [codeF, List.mem_cons, forall_eq_or_imp, code_zero_leaf t, codes_zero_iff f, heightF]
    constructor
    · rintro ⟨rfl, hf⟩
      simp [height, hf]
    · intro hh
      have ht := le_max_left (height t) (heightF f)
      have hf := le_max_right (height t) (heightF f)
      exact ⟨height_zero_leaf t (by omega), by omega⟩

private theorem flat_forest : ∀ f : Forest, heightF f = 0 → f = Forest.stars f.items.length
  | .nil, _ => rfl
  | .cons t f, hh => by
    change max (height t) (heightF f) = 0 at hh
    have ht := le_max_left (height t) (heightF f)
    have hf := le_max_right (height t) (heightF f)
    have he : t = .leaf := height_zero_leaf t (by omega)
    have htail := flat_forest f (by omega)
    change Forest.cons t f = Forest.cons .leaf (Forest.stars f.items.length)
    rw [he]
    exact congrArg (Forest.cons .leaf) htail

private theorem flat_tree_unique (t : Tree) (h : height t = 1) :
    t = .node (Forest.stars (leaves t)) := by
  cases t with
  | leaf => simp [height] at h
  | node f =>
    have hh : heightF f = 0 := by simpa [height] using h
    have hleaves : leavesF (Forest.stars f.items.length) = f.items.length := by
      induction f.items.length with
      | zero => rfl
      | succ n ih => simp [Forest.stars, leavesF, leaves, ih, Nat.add_comm]
    have he := flat_forest f hh
    have hw : leavesF f = f.items.length := (congrArg leavesF he).trans hleaves
    change Tree.node f = .node (.stars (leavesF f))
    rw [hw]
    exact congrArg Tree.node he

private theorem code_preserves_height_one {t u : Tree} (ht : height t = 1) (he : code t = code u) :
    height u = 1 := by
  cases t with
  | leaf => simp [height] at ht
  | node f =>
    cases u with
    | leaf => simp [code] at he
    | node g =>
      have hc : (codeF f).mergeSort (· ≤ ·) = (codeF g).mergeSort (· ≤ ·) :=
        encode_list_injective (Nat.add_left_cancel he)
      have hpg := List.mergeSort_perm (codeF g) (· ≤ ·)
      rw [← hc] at hpg
      have hp : (codeF f).Perm (codeF g) := (List.mergeSort_perm (codeF f) (· ≤ ·)).symm.trans hpg
      have hf : heightF f = 0 := by simpa [height] using ht
      have hzero := (codes_zero_iff f).mpr hf
      have hg := (codes_zero_iff g).mp (fun a ha => hzero a (hp.mem_iff.mpr ha))
      simp [height, hg]

/-- A prime permits only the star. A composite has a distinct height-two maximizer. -/
theorem unique_iff (n : ℕ) (hn : 0 < n) : count false n = 1 ↔ n = 1 ∨ n.Prime := by
  by_cases h : n = 1
  · subst n
    simp [count_one]
  have hn' : 1 < n := by omega
  have hs := (height_support n 1 hn').mpr ⟨le_rfl,
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn')⟩
  obtain ⟨star, hstar, hsheight⟩ := hs
  by_cases hp : n.Prime
  · have he : maxCodes false n = {code star} := by
      ext c
      change (∃ t, IsMax false n t ∧ code t = c) ↔ c = code star
      constructor
      · rintro ⟨t, ht, hc⟩
        have hb := (height_support n (height t) hn').mp ⟨t,ht,rfl⟩
        have hlen : n.primeFactorsList.length = 1 := by simp [Nat.primeFactorsList_prime hp]
        have hheight : height t = 1 := le_antisymm (hb.2.trans_eq hlen) hb.1
        have heq : t = star := (flat_tree_unique t hheight).trans
          ((congrArg (fun m => Tree.node (.stars m)) (ht.2.1.trans hstar.2.1.symm)).trans
            (flat_tree_unique star hsheight).symm)
        simpa [heq] using hc.symm
      · rintro rfl
        exact ⟨star,hstar,rfl⟩
    simp [count, he, hp]
  · have hlen : 2 ≤ n.primeFactorsList.length := by
      have hprod := Nat.prod_primeFactorsList hn.ne'
      cases he : n.primeFactorsList with
      | nil => simp [he] at hprod; omega
      | cons p ps =>
        cases ps with
        | nil =>
          have hpp := Nat.prime_of_mem_primeFactorsList (show p ∈ n.primeFactorsList by simp [he])
          have hz : p = n := by simpa [he] using hprod
          exact (hp (hz ▸ hpp)).elim
        | cons q ps => simp
    obtain ⟨t,ht,hh⟩ := (height_support n 2 hn').mpr ⟨by decide,hlen⟩
    simp only [h, hp, or_self, iff_false]
    intro hcount
    obtain ⟨c,hc⟩ := Set.ncard_eq_one.mp hcount
    have hs' : code star ∈ maxCodes false n := ⟨star,hstar,rfl⟩
    have ht' : code t ∈ maxCodes false n := ⟨t,ht,rfl⟩
    rw [hc] at hs' ht'
    have heq := (Set.mem_singleton_iff.mp hs').trans (Set.mem_singleton_iff.mp ht').symm
    have hsame := code_preserves_height_one hsheight heq
    omega

end B2Max
