module
public import I2Min.Tables
public import I2Min.Bounds
public noncomputable section
namespace I2Min

private def tablePrefix (N m : ℕ) (b g : ℕ → ℕ) : Prop :=
  b 1 = 0 ∧ g 1 = 1 ∧ ∀ n, 2 ≤ n → n ≤ m →
    (∀ i ∈ Finset.Icc 1 (n/2), b n ≤ price N b n i) ∧
    (splits N b n).Nonempty ∧
    g n = ∑ i ∈ splits N b n, if 2*i=n then (g i+1).choose 2 else g i*g (n-i)

private theorem table_prefix_exists (N m : ℕ) : ∃ b g, tablePrefix N m b g := by
  classical
  induction m with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 1, rfl, rfl, ?_⟩
    intro n h₁ h₂
    omega
  | succ m ih =>
    obtain ⟨b, g, hbase, hcount, hrows⟩ := ih
    by_cases hm : m=0
    · refine ⟨b, g, hbase, hcount, ?_⟩
      intro n h₁ h₂
      omega
    · let n := m+1
      let candidates := Finset.Icc 1 (n/2)
      let values := candidates.image (price N b n)
      have hv : values.Nonempty := by
        apply Finset.Nonempty.image
        exact ⟨1, Finset.mem_Icc.mpr ⟨by omega, by dsimp [n]; omega⟩⟩
      let best := values.min' hv
      let B := Function.update b n best
      have prices (k i : ℕ) (hk : k ≤ n) (hi : i ∈ Finset.Icc 1 (k/2)) :
          price N B k i = price N b k i := by
        have h := Finset.mem_Icc.mp hi
        have he₁ : i ≠ n := by dsimp [n] at *; omega
        have he₂ : k-i ≠ n := by dsimp [n] at *; omega
        simp [price, B, he₁, he₂]
      have hmin : ∀ i ∈ candidates, B n ≤ price N B n i := by
        intro i hi
        rw [prices n i le_rfl hi]
        change Function.update b n best n ≤ _
        rw [Function.update_self]
        exact values.min'_le _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      have hsplit : (splits N B n).Nonempty := by
        obtain ⟨i, hi, hx⟩ := Finset.mem_image.mp (values.min'_mem hv)
        refine ⟨i, ?_⟩
        rw [splits, Finset.mem_filter, prices n i le_rfl hi]
        refine ⟨hi, ?_⟩
        simpa [B, best] using hx
      let G := Function.update g n
        (∑ i ∈ splits N B n, if 2*i=n then (g i+1).choose 2 else g i*g (n-i))
      have subcounts (k i : ℕ) (hk : k ≤ n) (hi : i ∈ splits N B k) :
          (if 2*i=k then (G i+1).choose 2 else G i*G (k-i)) =
            (if 2*i=k then (g i+1).choose 2 else g i*g (k-i)) := by
        have hi' : i ∈ Finset.Icc 1 (k/2) := (Finset.mem_filter.mp hi).1
        have h := Finset.mem_Icc.mp hi'
        have he₁ : i ≠ n := by dsimp [n] at *; omega
        have he₂ : k-i ≠ n := by dsimp [n] at *; omega
        simp [G, he₁, he₂]
      have hn1 : 1 ≠ n := by dsimp [n]; omega
      refine ⟨B, G, by simpa [B, Function.update, hn1] using hbase,
        by simpa [G, Function.update, hn1] using hcount, ?_⟩
      intro k hk hkN
      by_cases hkn : k=n
      · rw [hkn]
        refine ⟨hmin, hsplit, ?_⟩
        change Function.update g n _ n = _
        rw [Function.update_self]
        exact Finset.sum_congr rfl (fun i hi => (subcounts n i le_rfl hi).symm)
      · have hkM : k ≤ m := by dsimp [n] at *; omega
        obtain ⟨hp, hD, hC⟩ := hrows k hk hkM
        have hB : B k = b k := by simp [B, hkn]
        have hG : G k = g k := by simp [G, hkn]
        have hSame : splits N B k = splits N b k := by
          ext i
          rw [splits, splits, Finset.mem_filter, Finset.mem_filter, hB]
          constructor <;> rintro ⟨hi, he⟩
          · exact ⟨hi, by rw [prices k i hkN hi] at he; exact he⟩
          · exact ⟨hi, by rw [prices k i hkN hi]; exact he⟩
        refine ⟨fun i hi => by rw [hB, prices k i hkN hi]; exact hp i hi,
          hSame.symm ▸ hD, ?_⟩
        rw [hG]
        calc
          _ = ∑ i ∈ splits N B k, if 2*i=k then (g i+1).choose 2 else g i*g (k-i) := by
            rw [hSame, hC]
          _ = _ := Finset.sum_congr rfl (fun i hi => (subcounts k i hkN hi).symm)

theorem table_exists (N : ℕ) (_hN : 1 ≤ N) : ∃ b g, tables N b g :=
  table_prefix_exists N N

theorem minimum_value (N n : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (hn : 3≤n ∧ n≤N) :
    ∃ t : Tree, t.size=n ∧ isMinimum t ∧ t.score=(b n : ℚ)/(unit N*(n-2) : ℕ) := by
  obtain ⟨t, hs, hg⟩ := grammar_attained N b g ht n (by omega) hn.2
  have hbound : t.size ≤ N := hs ▸ hn.2
  have htight := (scaled_eq_iff N b g ht t hbound).2 hg
  have hunit : (0 : ℚ) < unit N := Nat.cast_pos.mpr (unit_pos N)
  refine ⟨t, hs, ?_, ?_⟩
  · intro u hu
    have hu' : u.size ≤ N := hu ▸ hbound
    have hlow := scaled_lower N b g ht u hu'
    rw [hu, htight] at hlow
    exact (mul_le_mul_iff_right₀ hunit).mp hlow
  · rw [hs] at htight
    have hr : t.raw = (b n : ℚ) / unit N := by
      apply (eq_div_iff hunit.ne').mpr
      linarith
    simp [Tree.score, hs, hr, Nat.cast_mul, div_div]

theorem all_minimizers (N : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (t : Tree)
    (hn : t.size≤N) : isMinimum t ↔ grammar N b t := by
  have hunit : (0 : ℚ) < unit N := Nat.cast_pos.mpr (unit_pos N)
  rw [← scaled_eq_iff N b g ht t hn]
  constructor
  · intro hmin
    obtain ⟨u, hs, hg⟩ := grammar_attained N b g ht t.size (by have := t.size_pos; omega) hn
    have hbound : u.size ≤ N := hs ▸ hn
    have hopt := (scaled_eq_iff N b g ht u hbound).2 hg
    have hle := mul_le_mul_of_nonneg_left (hmin u hs) hunit.le
    rw [hs] at hopt
    linarith [scaled_lower N b g ht t hn]
  · intro htight u hs
    have hbound : u.size ≤ N := hs ▸ hn
    have hle := scaled_lower N b g ht u hbound
    rw [hs, htight] at hle
    exact (mul_le_mul_iff_right₀ hunit).mp hle

private theorem minimum_congr {t u : Tree} (h : t.code = u.code) :
    isMinimum t ↔ isMinimum u := by
  unfold isMinimum
  rw [Tree.size_of_code_eq h, Tree.raw_of_code_eq h]

private def best (n : ℕ) : Finset Tree := by
  classical
  exact ((allTrees n).filter isMinimum).image Tree.canonical

private theorem mem_best {n : ℕ} {t : Tree} :
    t ∈ best n ↔ t.canonical = t ∧ t.size = n ∧ isMinimum t := by
  classical
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨he, hm⟩ := Finset.mem_filter.mp hu
    have hc := u.canonical_code
    exact ⟨(u.canonical.code_eq_iff_canonical_eq u).mp hc,
      u.canonical_size.trans (size_of_mem_allTrees he), (minimum_congr hc).mpr hm⟩
  · rintro ⟨hc, hs, hm⟩
    have ht := t.mem_allTrees
    rw [hs] at ht
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,hm⟩, hc⟩

private theorem best_card (n : ℕ) : (best n).card = minimizingCount n := by
  classical
  have he : (best n).image Tree.code = ((allTrees n).filter isMinimum).image Tree.code := by
    unfold best
    rw [Finset.image_image]
    rw [show Tree.code ∘ Tree.canonical = Tree.code from funext Tree.canonical_code]
  unfold minimizingCount
  rw [← he, Finset.card_image_of_injOn]
  intro t ht u hu h
  exact ((mem_best.mp ht).1.symm.trans ((t.code_eq_iff_canonical_eq u).mp h)).trans
    (mem_best.mp hu).1

private theorem fork_canonical_eq {l r l' r' : Tree}
    (hl : l.canonical=l) (hr : r.canonical=r) (hl' : l'.canonical=l') (hr' : r'.canonical=r')
    (h : (Tree.fork l r).canonical = (Tree.fork l' r').canonical) :
    (l=l' ∧ r=r') ∨ (l=r' ∧ r=l') := by
  simp only [Tree.canonical] at h
  split at h <;> split at h <;> simp only [hl,hr,hl',hr',Tree.fork.injEq] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

private def forkCodes (i j : ℕ) : Finset Tree :=
  ((best i).product (best j)).image fun p => (Tree.fork p.1 p.2).canonical

private theorem mem_forkCodes {i j : ℕ} {z : Tree} :
    z ∈ forkCodes i j ↔ ∃ l ∈ best i, ∃ r ∈ best j, (Tree.fork l r).canonical = z := by
  constructor
  · intro hz
    obtain ⟨⟨l,r⟩, hp, he⟩ := Finset.mem_image.mp hz
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp
    exact ⟨l, hl, r, hr, he⟩
  · rintro ⟨l, hl, r, hr, he⟩
    exact Finset.mem_image.mpr ⟨(l,r), Finset.mem_product.mpr ⟨hl,hr⟩, he⟩

private def unorderedFork : Sym2 Tree → Tree :=
  Sym2.lift ⟨fun l r => (Tree.fork l r).canonical,
    fun l r => ((Tree.fork l r).code_eq_iff_canonical_eq _).mp
      (Tree.code_fork_comm l r)⟩

private theorem forkCodes_card {i j : ℕ} (hij : i ≤ j) :
    (forkCodes i j).card = if i=j then ((best i).card+1).choose 2 else
      (best i).card*(best j).card := by
  classical
  by_cases he : i=j
  · subst j
    have he' : forkCodes i i = (best i).sym2.image unorderedFork := by
      ext z
      rw [mem_forkCodes, Finset.mem_image]
      constructor
      · rintro ⟨l, hl, r, hr, hz⟩
        exact ⟨s(l,r), Finset.mk_mem_sym2_iff.mpr ⟨hl,hr⟩, hz⟩
      · rintro ⟨a, ha, hz⟩
        revert ha hz
        refine a.inductionOn ?_
        intro l r ha hz
        obtain ⟨hl,hr⟩ := Finset.mk_mem_sym2_iff.mp ha
        exact ⟨l, hl, r, hr, hz⟩
    rw [ite_eq_left rfl, he', Finset.card_image_of_injOn, Finset.card_sym2]
    intro a ha b hb hab
    revert ha hb hab
    refine a.inductionOn₂ b ?_
    intro l r l' r' ha hb hab
    obtain ⟨hl,hr⟩ := Finset.mk_mem_sym2_iff.mp ha
    obtain ⟨hl',hr'⟩ := Finset.mk_mem_sym2_iff.mp hb
    rcases fork_canonical_eq (mem_best.mp hl).1 (mem_best.mp hr).1
        (mem_best.mp hl').1 (mem_best.mp hr').1 hab with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,Sym2.eq_swap]
  · rw [ite_eq_right he, forkCodes, Finset.card_image_of_injOn]
    · exact Finset.card_product _ _
    rintro ⟨l,r⟩ ha ⟨l',r'⟩ hb hab
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp ha
    obtain ⟨hl',hr'⟩ := Finset.mem_product.mp hb
    rcases fork_canonical_eq (mem_best.mp hl).1 (mem_best.mp hr).1
        (mem_best.mp hl').1 (mem_best.mp hr').1 hab with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · exact (he ((mem_best.mp hl).2.1.symm.trans
        ((congrArg Tree.size h₁).trans (mem_best.mp hr').2.1))).elim

private theorem split_range {N n i : ℕ} {b : ℕ → ℕ} (hi : i ∈ splits N b n) :
    1 ≤ i ∧ i ≤ n-i :=
  have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  ⟨h.1, by omega⟩

private theorem best_split {N n : ℕ} {b g : ℕ → ℕ} (ht : tables N b g)
    (h₂ : 2 ≤ n) (hN : n ≤ N) :
    best n = (splits N b n).biUnion fun i => forkCodes i (n-i) := by
  classical
  ext z
  rw [Finset.mem_biUnion]
  constructor
  · intro hz
    obtain ⟨hc,hs,hm⟩ := mem_best.mp hz
    cases z with
    | leaf => simp [Tree.size] at hs; omega
    | fork l r =>
      change l.size+r.size=n at hs
      obtain ⟨hroot,hL,hR⟩ := (all_minimizers N b g ht _ (by simpa [Tree.size,hs] using hN)).mp hm
      have mem_child (u : Tree) (hu : u.size ≤ N) (hg : grammar N b u) :
          u.canonical ∈ best u.size :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨u.mem_allTrees,
          (all_minimizers N b g ht u hu).mpr hg⟩, rfl⟩
      have hmL := mem_child l (by omega) hL
      have hmR := mem_child r (by omega) hR
      have he : (Tree.fork l.canonical r.canonical).canonical = Tree.fork l r := by
        apply Eq.trans (((Tree.fork l.canonical r.canonical).code_eq_iff_canonical_eq _).mp _) hc
        simp [Tree.code, Tree.canonical_code]
      by_cases h : l.size ≤ r.size
      · have hj : n-l.size=r.size := by omega
        refine ⟨l.size, ?_, ?_⟩
        · simpa only [min_eq_left h, hs] using hroot
        · rw [hj]
          exact mem_forkCodes.mpr ⟨_, hmL, _, hmR, he⟩
      · have hj : n-r.size=l.size := by omega
        have hre : (Tree.fork r.canonical l.canonical).canonical =
            (Tree.fork l.canonical r.canonical).canonical :=
          ((Tree.fork r.canonical l.canonical).code_eq_iff_canonical_eq _).mp
            (Tree.code_fork_comm _ _)
        refine ⟨r.size, ?_, ?_⟩
        · simpa only [min_eq_right (by omega : r.size ≤ l.size), hs] using hroot
        · rw [hj]
          exact mem_forkCodes.mpr ⟨_, hmR, _, hmL, hre.trans he⟩
  · rintro ⟨i,hi,hz⟩
    obtain ⟨l,hl,r,hr,rfl⟩ := mem_forkCodes.mp hz
    obtain ⟨_,hsL,hmL⟩ := mem_best.mp hl
    obtain ⟨_,hsR,hmR⟩ := mem_best.mp hr
    have hRange := split_range hi
    have hs : (Tree.fork l r).size=n := by simp only [Tree.size,hsL,hsR]; omega
    have hgL := (all_minimizers N b g ht l (by omega)).mp hmL
    have hgR := (all_minimizers N b g ht r (by omega)).mp hmR
    have hg : grammar N b (Tree.fork l r) := by
      refine ⟨?_, hgL, hgR⟩
      change min l.size r.size ∈ splits N b (Tree.fork l r).size
      rw [hs,hsL,hsR,min_eq_left hRange.2]
      exact hi
    exact Finset.mem_image.mpr ⟨Tree.fork l r, Finset.mem_filter.mpr
      ⟨hs ▸ (Tree.fork l r).mem_allTrees, (all_minimizers N b g ht _ (hs.symm ▸ hN)).mpr hg⟩, rfl⟩

private theorem forkCodes_disjoint {N n : ℕ} {b : ℕ → ℕ} :
    (splits N b n : Set ℕ).PairwiseDisjoint (fun i => forkCodes i (n-i)) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨l,hl,r,hr,he⟩ := mem_forkCodes.mp hz
  obtain ⟨l',hl',r',hr',he'⟩ := mem_forkCodes.mp hz'
  obtain ⟨hCL,hSL,_⟩ := mem_best.mp hl
  obtain ⟨hCR,hSR,_⟩ := mem_best.mp hr
  obtain ⟨hCL',hSL',_⟩ := mem_best.mp hl'
  obtain ⟨hCR',hSR',_⟩ := mem_best.mp hr'
  have hi' := (split_range hi).2
  have hj' := (split_range hj).2
  rcases fork_canonical_eq hCL hCR hCL' hCR' (he.trans he'.symm) with ⟨h, _⟩ | ⟨h,k⟩
  · exact hne (hSL.symm.trans ((congrArg Tree.size h).trans hSL'))
  · have hx := congrArg Tree.size h
    have hy := congrArg Tree.size k
    apply hne
    omega

theorem minimizer_count (N n : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (hn : 1≤n ∧ n≤N) :
    minimizingCount n=g n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₁ : n=1
    · subst n
      rw [ht.2.1]
      have hm : isMinimum Tree.leaf := by
        intro u hu
        rw [Tree.size_eq_one hu]
      unfold minimizingCount
      rw [allTrees]
      simp [Finset.filter_singleton, hm]
    · have h₂ : 2 ≤ n := by omega
      rw [← best_card, best_split ht h₂ hn.2,
        Finset.card_biUnion forkCodes_disjoint, (ht.2.2 n h₂ hn.2).2.2]
      apply Finset.sum_congr rfl
      intro i hi
      have hp := split_range hi
      have hi' : i < n := by omega
      have hj' : n-i < n := by omega
      rw [forkCodes_card hp.2, best_card, best_card, ih i hi' (by omega),
        ih (n-i) hj' (by omega)]
      congr 1
      exact propext (by omega)

theorem certificates (N n : ℕ) (b g : ℕ → ℕ) (ht : tables N b g) (hn : 1≤n ∧ n≤N) :
    lowerCertificate n (fun s => (b s : ℚ)/unit N) ∧
    ∀ x, lowerCertificate n x → ∀ t : Tree, t.size=n → x n≤t.raw := by
  constructor
  · have hunit : (0 : ℚ) < unit N := Nat.cast_pos.mpr (unit_pos N)
    refine ⟨by simp [ht.1], ?_⟩
    intro i j hi hj hs
    obtain ⟨l, hl, _⟩ := grammar_attained N b g ht i hi (by omega)
    obtain ⟨r, hr, _⟩ := grammar_attained N b g ht j hj (by omega)
    have hb := fork_data N b g ht l r (by rw [hl,hr]; omega)
    rw [hl, hr] at hb
    have hc := (div_le_div_iff_of_pos_right hunit).mpr hb
    simpa only [add_div, mul_div_cancel_left₀ _ hunit.ne'] using hc
  · intro x hx t hs
    have aux : ∀ u : Tree, u.size ≤ n → x u.size ≤ u.raw := by
      intro u hu
      induction u with
      | leaf => simp [Tree.raw, Tree.size, hx.1]
      | fork l r hl hr =>
        have hp := l.size_pos
        have hq := r.size_pos
        have hus : l.size+r.size ≤ n := hu
        have hroot := hx.2 l.size r.size (by omega) (by omega) hus
        simp only [Tree.size, Tree.raw]
        linarith [hl (by omega), hr (by omega)]
    simpa only [hs] using aux t (by omega)

private def tenCosts : ℕ → ℕ
  | 3 => 840
  | 5 => 840
  | 6 => 420
  | 7 => 1008
  | 9 => 840
  | 10 => 630
  | _ => 0

private def tenCounts (n : ℕ) : ℕ := if n = 10 then 2 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tenRows : ∀ n : Fin 11, 2 ≤ n.val →
    (∀ i : Fin 11, i.val ∈ Finset.Icc 1 (n.val/2) →
      tenCosts n.val ≤ price 10 tenCosts n.val i.val) ∧
    (splits 10 tenCosts n.val).Nonempty ∧
    tenCounts n.val = ∑ i ∈ splits 10 tenCosts n.val,
      if 2*i=n.val then (tenCounts i+1).choose 2 else tenCounts i*tenCounts (n.val-i) := by
  decide +kernel

private theorem tenTables : tables 10 tenCosts tenCounts := by
  refine ⟨rfl,rfl,?_⟩
  intro n h₂ hn
  obtain ⟨hprices,hs,hc⟩ := tenRows ⟨n,by omega⟩ h₂
  refine ⟨?_,hs,hc⟩
  intro i hi
  have hiN := (Finset.mem_Icc.mp hi).2
  exact hprices ⟨i,by omega⟩ hi

theorem ten_ties : minimizingCount 10=2 ∧
    ∀ t : Tree, t.size=10 → isMinimum t → t.score=3/32 := by
  refine ⟨minimizer_count 10 10 tenCosts tenCounts tenTables (by decide), ?_⟩
  intro t hs hm
  obtain ⟨u,hu,hm',hscore⟩ := minimum_value 10 10 tenCosts tenCounts tenTables (by decide)
  have he := le_antisymm (hm u (hu.trans hs.symm)) (hm' t (hs.trans hu.symm))
  have hsame : t.score = u.score := by rw [Tree.score,Tree.score,he,hs,hu]
  rw [hsame,hscore]
  decide +kernel

end I2Min
