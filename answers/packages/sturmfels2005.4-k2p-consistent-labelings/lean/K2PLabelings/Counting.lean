import K2PLabelings.Realization

namespace K2PLabelings

open scoped BigOperators

/- `Code t a` records the two child-edge labels at each internal vertex and
the child records. It is an explicit finite encoding of valid edge labelings,
not a definition of their number. `codeEquivRaw` proves the encoding bijective. -/
def Code : Tree → Label → Type
  | .leaf, _ => PUnit
  | .fork l r, a =>
      Σ p : {p : Label × Label // p ∈ allowedPairs a}, Code l p.1.1 × Code r p.1.2

instance codeFintype : (t : Tree) → (a : Label) → Fintype (Code t a)
  | .leaf, _ => inferInstanceAs (Fintype PUnit)
  | .fork l r, a => by
      letI : (b : Label) → Fintype (Code l b) := codeFintype l
      letI : (b : Label) → Fintype (Code r b) := codeFintype r
      exact inferInstanceAs (Fintype
        (Σ p : {p : Label × Label // p ∈ allowedPairs a}, Code l p.1.1 × Code r p.1.2))

def decode : (t : Tree) → (a : Label) → Code t a → Raw t
  | .leaf, a, _ => a
  | .fork l r, a, ⟨p, cl, cr⟩ => (a, decode l p.1.1 cl, decode r p.1.2 cr)

@[simp] theorem top_decode (t : Tree) (a : Label) (c : Code t a) :
    top t (decode t a c) = a := by
  cases t <;> rfl

theorem decode_local (t : Tree) (a : Label) (c : Code t a) :
    Local t (decode t a c) := by
  induction t generalizing a with
  | leaf => trivial
  | fork l r ihl ihr =>
      rcases c with ⟨p, cl, cr⟩
      refine ⟨?_, ihl _ cl, ihr _ cr⟩
      change Compatible a (top l (decode l p.1.1 cl)) (top r (decode r p.1.2 cr))
      rw [top_decode, top_decode]
      exact p.2

def encode : (t : Tree) → (x : Raw t) → Local t x → Code t (top t x)
  | .leaf, _, _ => PUnit.unit
  | .fork l r, x, hx =>
      ⟨⟨(top l x.2.1, top r x.2.2), hx.1⟩,
        encode l x.2.1 hx.2.1, encode r x.2.2 hx.2.2⟩

theorem decode_encode (t : Tree) (x : Raw t) (hx : Local t x) :
    decode t (top t x) (encode t x hx) = x := by
  induction t with
  | leaf => rfl
  | fork l r ihl ihr =>
      rcases x with ⟨a, xl, xr⟩
      change (a, decode l (top l xl) (encode l xl hx.2.1),
        decode r (top r xr) (encode r xr hx.2.2)) = (a, xl, xr)
      rw [ihl xl hx.2.1, ihr xr hx.2.2]

theorem decode_injective (t : Tree) :
    Function.Injective (fun c : Σ a, Code t a => decode t c.1 c.2) := by
  induction t with
  | leaf =>
      rintro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩ h
      cases h
      rfl
  | fork l r ihl ihr =>
      rintro ⟨a, ⟨⟨⟨b, c⟩, hp⟩, xl, xr⟩⟩
        ⟨a', ⟨⟨⟨b', c'⟩, hp'⟩, yl, yr⟩⟩ h
      have ha : a = a' := congrArg Prod.fst h
      have hl : (⟨b, xl⟩ : Σ stem, Code l stem) = ⟨b', yl⟩ :=
        ihl (congrArg (fun decoded => decoded.2.1) h)
      have hr : (⟨c, xr⟩ : Σ stem, Code r stem) = ⟨c', yr⟩ :=
        ihr (congrArg (fun decoded => decoded.2.2) h)
      cases ha
      cases hl
      cases hr
      rfl

noncomputable def codeEquivRaw (t : Tree) :
    (Σ a, Code t a) ≃ {x : Raw t // Local t x} :=
  Equiv.ofBijective
    (fun c => ⟨decode t c.1 c.2, decode_local t c.1 c.2⟩)
    ⟨fun _ _ h => decode_injective t (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      exact ⟨⟨top t x, encode t x hx⟩, Subtype.ext (decode_encode t x hx)⟩⟩

def localEquivImage (t : Tree) : {x : Raw t // Local t x} ≃ Set.range (induced t) where
  toFun x := ⟨x.1, (local_iff_image t x.1).mp x.2⟩
  invFun x := ⟨x.1, (local_iff_image t x.1).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rootCount (t : Tree) (a : Label) : ℕ := Fintype.card (Code t a)

theorem sum_labels (f : Label → ℕ) :
    ∑ a : Label, f a = f .z + f .o + f .s := by
  have hu : (Finset.univ : Finset Label) = {.z, .o, .s} := by decide
  simp [hu, add_assoc]

@[simp] theorem rootCount_leaf (a : Label) : rootCount .leaf a = 1 := by
  change Fintype.card PUnit = 1
  exact Fintype.card_unique

theorem rootCount_fork (l r : Tree) (a : Label) :
    rootCount (.fork l r) a =
      ∑ p ∈ allowedPairs a, rootCount l p.1 * rootCount r p.2 := by
  unfold rootCount
  change Fintype.card
    (Σ p : {p : Label × Label // p ∈ allowedPairs a}, Code l p.1.1 × Code r p.1.2) = _
  simp only [Fintype.card_sigma, Fintype.card_prod]
  exact Finset.sum_coe_sort (allowedPairs a)
    (fun p => Fintype.card (Code l p.1) * Fintype.card (Code r p.2))

theorem rootCount_z (l r : Tree) :
    rootCount (.fork l r) .z = rootCount l .z * rootCount r .z +
      rootCount l .o * rootCount r .o + rootCount l .s * rootCount r .s := by
  rw [rootCount_fork]
  simp [allowedPairs, add_assoc]

theorem rootCount_o (l r : Tree) :
    rootCount (.fork l r) .o = rootCount l .z * rootCount r .o +
      rootCount l .o * rootCount r .z + rootCount l .s * rootCount r .s := by
  rw [rootCount_fork]
  simp [allowedPairs, add_assoc]

theorem rootCount_s (l r : Tree) :
    rootCount (.fork l r) .s = rootCount l .z * rootCount r .s +
      rootCount l .o * rootCount r .s + rootCount l .s * rootCount r .z +
      rootCount l .s * rootCount r .o := by
  rw [rootCount_fork]
  simp [allowedPairs, add_assoc]

theorem imageSize_sum (t : Tree) :
    imageSize t = rootCount t .z + rootCount t .o + rootCount t .s := by
  classical
  unfold imageSize
  rw [← Fintype.card_congr ((codeEquivRaw t).trans (localEquivImage t))]
  simpa only [Fintype.card_sigma, rootCount] using sum_labels (rootCount t)

theorem pairMul_assoc (x y z : ℕ × ℕ) :
    pairMul (pairMul x y) z = pairMul x (pairMul y z) := by
  apply Prod.ext <;> simp only [pairMul] <;> ring

@[simp] theorem pairMul_one (x : ℕ × ℕ) : pairMul x (1, 0) = x := by
  apply Prod.ext <;> simp [pairMul]

theorem transfer_add (m n : ℕ) : transfer (m + n) = pairMul (transfer m) (transfer n) := by
  induction n with
  | zero => simp [transfer]
  | succ n ih =>
      change pairMul (transfer (m + n)) (2, 1) =
        pairMul (transfer m) (pairMul (transfer n) (2, 1))
      rw [ih, pairMul_assoc]

theorem rootCount_transfer (t : Tree) :
    rootCount t .o = rootCount t .z ∧
      2 * rootCount t .z = (transfer t.leaves).1 ∧
      rootCount t .s = (transfer t.leaves).2 := by
  induction t with
  | leaf => norm_num [Tree.leaves, transfer, pairMul]
  | fork l r ihl ihr =>
      constructor
      · rw [rootCount_o, rootCount_z, ihl.1, ihr.1]
      constructor
      · rw [rootCount_z, ihl.1, ihr.1]
        simp only [Tree.leaves, transfer_add, pairMul]
        rw [← ihl.2.1, ← ihr.2.1, ← ihl.2.2, ← ihr.2.2]
        ring
      · rw [rootCount_s, ihl.1, ihr.1]
        simp only [Tree.leaves, transfer_add, pairMul]
        rw [← ihl.2.1, ← ihr.2.1, ← ihl.2.2, ← ihr.2.2]
        ring

theorem image_size_transfer (t : Tree) :
    imageSize t = (transfer t.leaves).1 + (transfer t.leaves).2 := by
  have h := rootCount_transfer t
  rw [imageSize_sum, h.1, ← h.2.1, ← h.2.2]
  omega

theorem image_size_number (t : Tree) : imageSize t = number (t.leaves + 1) := by
  simpa only [number, Nat.add_sub_cancel] using image_size_transfer t

theorem shape_independent (t u : Tree) (h : t.leaves = u.leaves) :
    imageSize t = imageSize u := by
  rw [image_size_transfer, image_size_transfer, h]

theorem number_initial : number 1 = 1 ∧ number 2 = 3 := by
  norm_num [number, transfer, pairMul]

theorem number_recurrence (n : ℕ) :
    number (n + 3) + 2 * number (n + 1) = 4 * number (n + 2) := by
  change ((transfer (n + 2)).1 + (transfer (n + 2)).2) +
    2 * ((transfer n).1 + (transfer n).2) =
      4 * ((transfer (n + 1)).1 + (transfer (n + 1)).2)
  simp only [transfer, pairMul]
  ring

theorem transfer_evaluate (r : ℝ) (hr : r * r = 2) (n : ℕ) :
    ((transfer n).1 : ℝ) + r * ((transfer n).2 : ℝ) = (2 + r) ^ n := by
  induction n with
  | zero => norm_num [transfer]
  | succ n ih =>
      simp only [transfer, pairMul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      calc
        _ = (((transfer n).1 : ℝ) + r * ((transfer n).2 : ℝ)) * (2 + r) := by
          linear_combination -((transfer n).2 : ℝ) * hr
        _ = (2 + r) ^ (n + 1) := by rw [ih, pow_succ]

theorem image_size_closed (t : Tree) :
    4 * (imageSize t : ℝ) =
      (2 + Real.sqrt 2) ^ (t.leaves + 1) +
      (2 - Real.sqrt 2) ^ (t.leaves + 1) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hm : (-Real.sqrt 2) * (-Real.sqrt 2) = 2 := by nlinarith [hs]
  have hp := transfer_evaluate (Real.sqrt 2) hs t.leaves
  have hn := transfer_evaluate (-Real.sqrt 2) hm t.leaves
  rw [image_size_transfer]
  push_cast
  rw [pow_succ, pow_succ, ← hp]
  have he : (2 - Real.sqrt 2) ^ t.leaves =
      ((transfer t.leaves).1 : ℝ) - Real.sqrt 2 * ((transfer t.leaves).2 : ℝ) := by
    simpa only [sub_eq_add_neg, neg_mul] using hn.symm
  rw [he]
  linear_combination -2 * ((transfer t.leaves).2 : ℝ) * hs

end K2PLabelings
