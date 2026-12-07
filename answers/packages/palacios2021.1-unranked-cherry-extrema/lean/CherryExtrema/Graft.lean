module

public import CherryExtrema.Shapes

@[expose] public section

namespace CherryExtrema

def graft (a b : Shape) : Shape :=
  match a with
  | .leaf => b
  | .fork l r =>
      if r.height ≤ l.height then join (graft l b) r else join l (graft r b)

theorem graft_leaves (a b : Shape) : (graft a b).leaves + 1 = a.leaves + b.leaves := by
  induction a with
  | leaf => simp [graft, Shape.leaves, Nat.add_comm]
  | fork l r hl hr =>
    simp only [graft, Shape.leaves]
    split <;> rw [leaves_join] <;> omega

theorem graft_height (a b : Shape) : (graft a b).height = a.height + b.height := by
  induction a with
  | leaf => simp [graft, Shape.height]
  | fork l r hl hr =>
    simp only [graft, Shape.height]
    split
    next h =>
      rw [height_join, hl, max_eq_left h, max_eq_left (by omega : r.height ≤ l.height + b.height)]
      omega
    next h =>
      have h' : l.height ≤ r.height := by omega
      rw [height_join, hr, max_eq_right h', max_eq_right (by omega : l.height ≤ r.height + b.height)]
      omega

theorem graft_canonical (a b : Shape) (ha : a.canonical = a) (hb : b.canonical = b) :
    (graft a b).canonical = graft a b := by
  induction a with
  | leaf => exact hb
  | fork l r hl hr =>
    obtain ⟨lC, rC⟩ := canonical_children ha
    simp only [graft]
    split
    · exact canonical_join (hl lC) rC
    · exact canonical_join lC (hr rC)

def recover (n : ℕ) (t : Shape) : Option (Shape × Shape) :=
  if t.leaves = n then some (.leaf, t)
  else
    match t with
    | .leaf => none
    | .fork l r =>
      if r.height < l.height then (recover n l).map (fun p => (join p.1 r, p.2))
      else if l.height < r.height then (recover n r).map (fun p => (join l p.1, p.2))
      else none

private theorem recover_join_left (a b : Shape) (n : ℕ)
    (different : a.leaves + b.leaves ≠ n) (taller : b.height < a.height) :
    recover n (join a b) = (recover n a).map (fun p => (join p.1 b, p.2)) := by
  unfold join
  split
  · simp [recover, Shape.leaves, different, taller, join]
  · have different' : b.leaves + a.leaves ≠ n := by omega
    have order : ¬ a.height < b.height := by omega
    simp only [recover, Shape.leaves, ite_eq_right different', ite_eq_right order, ite_eq_left taller]
    congr 1
    funext p
    change (join b p.1, p.2) = (join p.1 b, p.2)
    rw [join_comm b p.1]

theorem recover_graft (a b : Shape) (ha : a.canonical = a) (hb : 2 ≤ b.leaves) :
    recover b.leaves (graft a b) = some (a, b) := by
  have heightB : 0 < b.height := by
    cases b <;> simp [Shape.leaves, Shape.height] at hb ⊢
  induction a with
  | leaf => cases b <;> simp [graft, recover]
  | fork l r hl hr =>
    obtain ⟨lC, rC⟩ := canonical_children ha
    have original : join l r = .fork l r := by simpa [canonical_fork, lC, rC] using ha
    simp only [graft]
    split
    next h =>
      have different : (graft l b).leaves + r.leaves ≠ b.leaves := by
        have h₁ := graft_leaves l b
        have h₂ := leaves_pos l
        have h₃ := leaves_pos r
        omega
      have taller : r.height < (graft l b).height := by rw [graft_height]; omega
      rw [recover_join_left _ _ _ different taller, hl lC]
      simp [original]
    next h =>
      have different : (graft r b).leaves + l.leaves ≠ b.leaves := by
        have h₁ := graft_leaves r b
        have h₂ := leaves_pos l
        have h₃ := leaves_pos r
        omega
      have taller : l.height < (graft r b).height := by rw [graft_height]; omega
      rw [join_comm l (graft r b), recover_join_left _ _ _ different taller, hr rC]
      simp [join_comm r l, original]

private theorem recover_small (t : Shape) (n : ℕ) (h : t.leaves < n) :
    recover n t = none := by
  induction t with
  | leaf =>
    have neq : (1 : ℕ) ≠ n := by simpa [Shape.leaves] using ne_of_lt h
    simp [recover, Shape.leaves, neq]
  | fork l r hl hr =>
    have neq : l.leaves + r.leaves ≠ n := by simpa [Shape.leaves] using ne_of_lt h
    have hsum : l.leaves + r.leaves < n := h
    simp [recover, Shape.leaves, neq, hl (by omega), hr (by omega)]

private theorem recover_join_none (a b : Shape) (n : ℕ)
    (neq : a.leaves + b.leaves ≠ n)
    (ha : recover n a = none) (hb : recover n b = none) :
    recover n (join a b) = none := by
  have other : b.leaves + a.leaves ≠ n := by omega
  unfold join
  split <;> simp [recover, Shape.leaves, neq, other, ha, hb]

private def extend (t : Shape) : ℕ → Shape
  | 0 => t
  | k + 1 => join (extend t k) .leaf

private theorem extend_size (t : Shape) (k : ℕ) : (extend t k).leaves = t.leaves + k := by
  induction k with
  | zero => simp [extend]
  | succ k ih =>
    simp [extend, leaves_join, ih, Shape.leaves, Nat.add_assoc]

private theorem extend_canonical {t : Shape} (ht : t.canonical = t) (k : ℕ) :
    (extend t k).canonical = extend t k := by
  induction k with
  | zero => exact ht
  | succ k ih => exact canonical_join ih rfl

private theorem extend_none (t : Shape) (n k : ℕ) (size : n < t.leaves) (positive : 0 < t.height)
    (missing : recover n t = none) : recover n (extend t k) = none := by
  induction k with
  | zero => exact missing
  | succ k ih =>
    have heightP : 0 < (extend t k).height := by
      cases k with
      | zero => exact positive
      | succ k => rw [extend, height_join]; omega
    rw [extend, recover_join_left]
    · simp [ih]
    · rw [extend_size, Shape.leaves]; omega
    · exact heightP

private theorem large_hole (a b : ℕ) (hb : 2 ≤ b) (h : b < a) :
    ∃ t ∈ shapes (a + b - 1), recover b t = none := by
  let s := comb (b-1)
  have sSize : s.leaves = b := by dsimp [s]; rw [comb_size]; omega
  have sCan : s.canonical = s := comb_canonical _
  let twin := join s s
  have twinSize : twin.leaves = b+b := by dsimp [twin]; rw [leaves_join, sSize]
  have twinCan : twin.canonical = twin := canonical_join sCan sCan
  have twinH : 0 < twin.height := by dsimp [twin]; rw [height_join]; omega
  have absent : recover b twin = none := by
    have b0 : b ≠ 0 := by omega
    simp [twin, join, recover, Shape.leaves, sSize, b0]
  let k := a - b - 1
  refine ⟨extend twin k, (mem_shapes _ _).mpr ⟨extend_canonical twinCan k, ?_⟩, ?_⟩
  · rw [extend_size, twinSize]
    dsimp [k]
    omega
  · apply extend_none twin b k (by omega) twinH absent

private theorem diagonal_hole (b : ℕ) (hb : 3 ≤ b) :
    ∃ t ∈ shapes (b + b - 1), recover b t = none := by
  let x := comb (b-2)
  let y := comb 1
  let z := comb (b-3)
  let top := join x y
  have xN : x.leaves = b-1 := by dsimp [x]; rw [comb_size]; omega
  have yN : y.leaves = 2 := comb_size _
  have zN : z.leaves = b-2 := by dsimp [z]; rw [comb_size]; omega
  have tN : top.leaves = b+1 := by dsimp [top]; rw [leaves_join, xN, yN]; omega
  have tCan : top.canonical = top := canonical_join (comb_canonical _) (comb_canonical _)
  have tFail : recover b top = none :=
    recover_join_none x y b (by omega) (recover_small x b (by omega)) (recover_small y b (by omega))
  refine ⟨join top z, (mem_shapes _ _).mpr
    ⟨canonical_join tCan (comb_canonical _), by rw [leaves_join]; omega⟩, ?_⟩
  exact recover_join_none top z b (by omega) tFail (recover_small z b (by omega))

private theorem graft_bound_ordered (a b : ℕ) (hb : 2 ≤ b) (order : b ≤ a) :
    W a * W b ≤ W (a+b-1) ∧ (W a * W b = W (a+b-1) ↔ a=2 ∧ b=2) := by
  let image := ((shapes a) ×ˢ (shapes b)).image (fun pair => graft pair.1 pair.2)
  have count : image.card = W a * W b := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_product _ _
    · rintro ⟨p,q⟩ hPair ⟨r,s⟩ hPair' h
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hPair
      obtain ⟨hr,hs⟩ := Finset.mem_product.mp hPair'
      obtain ⟨pC,_⟩ := (mem_shapes _ _).mp hp
      obtain ⟨_,qN⟩ := (mem_shapes _ _).mp hq
      obtain ⟨rC,_⟩ := (mem_shapes _ _).mp hr
      obtain ⟨_,sN⟩ := (mem_shapes _ _).mp hs
      change q.leaves = b at qN
      change s.leaves = b at sN
      have e := congrArg (recover b) h
      change recover b (graft p q) = recover b (graft r s) at e
      have pRecovered := recover_graft p q pC (by omega)
      have rRecovered := recover_graft r s rC (by omega)
      rw [qN] at pRecovered
      rw [sN] at rRecovered
      exact Option.some.inj (pRecovered.symm.trans (e.trans rRecovered))
  have below : image ⊆ shapes (a+b-1) := by
    intro t ht
    obtain ⟨⟨p,q⟩, hPair, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hPair
    obtain ⟨pC,pN⟩ := (mem_shapes _ _).mp hp
    obtain ⟨qC,qN⟩ := (mem_shapes _ _).mp hq
    change p.leaves = a at pN
    change q.leaves = b at qN
    exact (mem_shapes _ _).mpr ⟨graft_canonical p q pC qC, by
      change (graft p q).leaves = a+b-1
      have eq := graft_leaves p q
      omega⟩
  have strict (hole : ∃ t ∈ shapes (a+b-1), recover b t = none) :
      W a * W b < W (a+b-1) := by
    rw [← count]
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset below).mpr
    obtain ⟨t, ht, absent⟩ := hole
    refine ⟨t, ht, ?_⟩
    intro inImage
    obtain ⟨⟨p,q⟩, hpq, rfl⟩ := Finset.mem_image.mp inImage
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    have pC : p.canonical = p := ((mem_shapes _ _).mp hp).1
    have qN : q.leaves = b := ((mem_shapes _ _).mp hq).2
    change recover b (graft p q) = none at absent
    have e := recover_graft p q pC (by omega)
    rw [qN, absent] at e
    contradiction
  refine ⟨by rw [← count]; exact Finset.card_le_card below, ?_⟩
  constructor
  · intro eq
    by_cases h : b < a
    · exact False.elim ((strict (large_hole a b hb h)).ne eq)
    · have ab : a = b := by omega
      have b2 : b = 2 := by
        by_contra notTwo
        have hole := diagonal_hole b (by omega)
        rw [ab] at eq
        exact (strict (ab ▸ hole)).ne (ab.symm ▸ eq)
      omega
  · rintro ⟨rfl,rfl⟩
    norm_num [W_small.2.1, W_small.2.2]

theorem graft_inequality (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    W a * W b ≤ W (a+b-1) ∧
    (W a * W b = W (a+b-1) ↔ a = 1 ∨ b = 1 ∨ (a=2 ∧ b=2)) := by
  by_cases a1 : a = 1
  · subst a
    simp [W_small.1, show 1 + b - 1 = b from by omega]
  by_cases b1 : b = 1
  · subst b
    simp [W_small.1, a1]
  rcases le_total b a with order | order
  · simpa [a1,b1] using graft_bound_ordered a b (by omega) order
  · simpa [a1,b1, Nat.add_comm, Nat.mul_comm, and_comm] using
      graft_bound_ordered b a (by omega) order

end CherryExtrema
