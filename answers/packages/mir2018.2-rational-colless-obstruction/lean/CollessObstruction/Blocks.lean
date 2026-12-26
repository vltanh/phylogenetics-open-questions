import CollessObstruction.Defs

namespace CollessObstruction

/-! A small dynamic-programming certificate counts words of product 2^a 3^b.
`Code` is a finite type, not an enumeration of its (very many) elements.
The three constructors are the first letters 2, 3 and 4. -/

def Code : ℕ → (ℕ → Type)
  | 0 => fun _ => Unit
  | 1 => fun b => Nat.rec Unit (fun _ previous => Unit ⊕ previous) b
  | a + 2 => fun b => Nat.rec (Code (a + 1) 0 ⊕ Code a 0)
      (fun j previous => Code (a + 1) (j + 1) ⊕ (previous ⊕ Code a (j + 1))) b

def codeFintype : (a b : ℕ) → Fintype (Code a b)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | 1, 0 => inferInstanceAs (Fintype Unit)
  | 1, b + 1 => by
      letI := codeFintype 0 (b + 1)
      letI := codeFintype 1 b
      exact inferInstanceAs (Fintype (Code 0 (b + 1) ⊕ Code 1 b))
  | a + 2, 0 => by
      letI := codeFintype (a + 1) 0
      letI := codeFintype a 0
      exact inferInstanceAs (Fintype (Code (a + 1) 0 ⊕ Code a 0))
  | a + 2, b + 1 => by
      letI := codeFintype (a + 1) (b + 1)
      letI := codeFintype (a + 2) b
      letI := codeFintype a (b + 1)
      exact inferInstanceAs
        (Fintype (Code (a + 1) (b + 1) ⊕ (Code (a + 2) b ⊕ Code a (b + 1))))
termination_by a b => a + b
decreasing_by all_goals omega

instance (a b : ℕ) : Fintype (Code a b) := codeFintype a b

def codeCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, 0 => 1
  | 1, b + 1 => codeCount 0 (b + 1) + codeCount 1 b
  | a + 2, 0 => codeCount (a + 1) 0 + codeCount a 0
  | a + 2, b + 1 =>
      codeCount (a + 1) (b + 1) + (codeCount (a + 2) b + codeCount a (b + 1))
termination_by a b => a + b
decreasing_by all_goals omega

def encode : (a b : ℕ) → Code a b → List ℕ
  | 0, b, _ => List.replicate b 3
  | 1, 0, _ => [2]
  | 1, b + 1, .inl x => 2 :: encode 0 (b + 1) x
  | 1, b + 1, .inr x => 3 :: encode 1 b x
  | a + 2, 0, .inl x => 2 :: encode (a + 1) 0 x
  | a + 2, 0, .inr x => 4 :: encode a 0 x
  | a + 2, b + 1, .inl x => 2 :: encode (a + 1) (b + 1) x
  | a + 2, b + 1, .inr (.inl x) => 3 :: encode (a + 2) b x
  | a + 2, b + 1, .inr (.inr x) => 4 :: encode a (b + 1) x
termination_by a b _ => a + b
decreasing_by all_goals omega

theorem code_card : ∀ a b, Fintype.card (Code a b) = codeCount a b
  | 0, b => by
      calc
        Fintype.card (Code 0 b) = Fintype.card Unit := Fintype.card_congr (Equiv.refl _)
        _ = codeCount 0 b := by rw [codeCount]; simp
  | 1, 0 => by
      calc
        Fintype.card (Code 1 0) = Fintype.card Unit := Fintype.card_congr (Equiv.refl _)
        _ = codeCount 1 0 := by rw [codeCount]; simp
  | 1, b + 1 => by
      calc
        Fintype.card (Code 1 (b + 1)) = Fintype.card (Code 0 (b + 1) ⊕ Code 1 b) :=
          Fintype.card_congr (Equiv.refl _)
        _ = codeCount 1 (b + 1) := by
          rw [codeCount, Fintype.card_sum, code_card 0 (b + 1), code_card 1 b]
  | a + 2, 0 => by
      calc
        Fintype.card (Code (a + 2) 0) = Fintype.card (Code (a + 1) 0 ⊕ Code a 0) :=
          Fintype.card_congr (Equiv.refl _)
        _ = codeCount (a + 2) 0 := by
          rw [codeCount, Fintype.card_sum, code_card (a + 1) 0, code_card a 0]
  | a + 2, b + 1 => by
      calc
        Fintype.card (Code (a + 2) (b + 1)) =
            Fintype.card (Code (a + 1) (b + 1) ⊕
              (Code (a + 2) b ⊕ Code a (b + 1))) :=
          Fintype.card_congr (Equiv.refl _)
        _ = codeCount (a + 2) (b + 1) := by
          rw [codeCount, Fintype.card_sum, Fintype.card_sum,
            code_card (a + 1) (b + 1), code_card (a + 2) b, code_card a (b + 1)]
termination_by a b => a + b
decreasing_by all_goals omega

theorem allowed_cons {d : ℕ} {w : List ℕ}
    (hd : d = 2 ∨ d = 3 ∨ d = 4) (hw : Allowed w) : Allowed (d :: w) := by
  intro k hk
  rcases List.mem_cons.mp hk with h | h
  · simpa [h] using hd
  · exact hw k h

theorem encode_allowed : ∀ a b (x : Code a b), Allowed (encode a b x)
  | 0, b, _ => by simp [encode, Allowed]
  | 1, 0, _ => by simp [encode, Allowed]
  | 1, b + 1, .inl x => by
      simpa only [encode] using allowed_cons (Or.inl rfl) (encode_allowed 0 (b + 1) x)
  | 1, b + 1, .inr x => by
      simpa only [encode] using allowed_cons (Or.inr (Or.inl rfl)) (encode_allowed 1 b x)
  | a + 2, 0, .inl x => by
      simpa only [encode] using allowed_cons (Or.inl rfl) (encode_allowed (a + 1) 0 x)
  | a + 2, 0, .inr x => by
      simpa only [encode] using allowed_cons (Or.inr (Or.inr rfl)) (encode_allowed a 0 x)
  | a + 2, b + 1, .inl x => by
      simpa only [encode] using allowed_cons (Or.inl rfl) (encode_allowed (a + 1) (b + 1) x)
  | a + 2, b + 1, .inr (.inl x) => by
      simpa only [encode] using allowed_cons (Or.inr (Or.inl rfl)) (encode_allowed (a + 2) b x)
  | a + 2, b + 1, .inr (.inr x) => by
      simpa only [encode] using allowed_cons (Or.inr (Or.inr rfl)) (encode_allowed a (b + 1) x)
termination_by a b _ => a + b
decreasing_by all_goals omega

theorem encode_product : ∀ a b (x : Code a b),
    (encode a b x).prod = 2 ^ a * 3 ^ b
  | 0, b, _ => by simp [encode]
  | 1, 0, _ => by norm_num [encode]
  | 1, b + 1, .inl x => by
      rw [encode, List.prod_cons, encode_product 0 (b + 1) x]
      simp
  | 1, b + 1, .inr x => by
      rw [encode, List.prod_cons, encode_product 1 b x]
      simp [pow_succ]
      ring
  | a + 2, 0, .inl x => by
      rw [encode, List.prod_cons, encode_product (a + 1) 0 x]
      simp [pow_succ]
      ring
  | a + 2, 0, .inr x => by
      rw [encode, List.prod_cons, encode_product a 0 x]
      simp [pow_succ]
      ring
  | a + 2, b + 1, .inl x => by
      rw [encode, List.prod_cons, encode_product (a + 1) (b + 1) x]
      simp [pow_succ]
      ring
  | a + 2, b + 1, .inr (.inl x) => by
      rw [encode, List.prod_cons, encode_product (a + 2) b x]
      simp [pow_succ]
      ring
  | a + 2, b + 1, .inr (.inr x) => by
      rw [encode, List.prod_cons, encode_product a (b + 1) x]
      simp [pow_succ]
      ring
termination_by a b _ => a + b
decreasing_by all_goals omega

theorem encode_injective : ∀ a b, Function.Injective (encode a b)
  | 0, _ => by
      intro x y _
      cases x
      cases y
      rfl
  | 1, 0 => by
      intro x y _
      cases x
      cases y
      rfl
  | 1, b + 1 => by
      intro x y h
      rcases x with x | x
      · rcases y with y | y
        · exact congrArg Sum.inl (encode_injective 0 (b + 1) (by cases x; cases y; rfl))
        · simp only [encode] at h
          have bad : (2 : ℕ) = 3 := (List.cons.inj h).1
          omega
      · rcases y with y | y
        · simp only [encode] at h
          have bad : (3 : ℕ) = 2 := (List.cons.inj h).1
          omega
        · simp only [encode] at h
          exact congrArg Sum.inr (encode_injective 1 b (List.cons.inj h).2)
  | a + 2, 0 => by
      intro x y h
      rcases x with x | x
      · rcases y with y | y
        · simp only [encode] at h
          exact congrArg Sum.inl (encode_injective (a + 1) 0 (List.cons.inj h).2)
        · simp only [encode] at h
          have bad : (2 : ℕ) = 4 := (List.cons.inj h).1
          omega
      · rcases y with y | y
        · simp only [encode] at h
          have bad : (4 : ℕ) = 2 := (List.cons.inj h).1
          omega
        · simp only [encode] at h
          exact congrArg Sum.inr (encode_injective a 0 (List.cons.inj h).2)
  | a + 2, b + 1 => by
      intro x y h
      rcases x with x | x | x
      · rcases y with y | y | y
        · simp only [encode] at h
          exact congrArg Sum.inl (encode_injective (a + 1) (b + 1) (List.cons.inj h).2)
        · simp only [encode] at h
          have bad : (2 : ℕ) = 3 := (List.cons.inj h).1
          omega
        · simp only [encode] at h
          have bad : (2 : ℕ) = 4 := (List.cons.inj h).1
          omega
      · rcases y with y | y | y
        · simp only [encode] at h
          have bad : (3 : ℕ) = 2 := (List.cons.inj h).1
          omega
        · simp only [encode] at h
          exact congrArg (Sum.inr ∘ Sum.inl) (encode_injective (a + 2) b (List.cons.inj h).2)
        · simp only [encode] at h
          have bad : (3 : ℕ) = 4 := (List.cons.inj h).1
          omega
      · rcases y with y | y | y
        · simp only [encode] at h
          have bad : (4 : ℕ) = 2 := (List.cons.inj h).1
          omega
        · simp only [encode] at h
          have bad : (4 : ℕ) = 3 := (List.cons.inj h).1
          omega
        · simp only [encode] at h
          exact congrArg (Sum.inr ∘ Sum.inr) (encode_injective a (b + 1) (List.cons.inj h).2)
termination_by a b => a + b
decreasing_by all_goals omega

/-- Index the same recursively constructed words by their certified cardinality.
Keeping the indices abstract here avoids expanding the recursive sum type at a
large concrete cell. -/
noncomputable def indexedWord (a b r : ℕ) (h : codeCount a b = r) : Fin r → List ℕ :=
  fun i => encode a b ((Fintype.equivFin (Code a b)).symm
    (finCongr ((code_card a b).trans h).symm i))

theorem indexedWord_allowed (a b r : ℕ) (h : codeCount a b = r) (i : Fin r) :
    Allowed (indexedWord a b r h i) :=
  encode_allowed a b _

theorem indexedWord_product (a b r : ℕ) (h : codeCount a b = r) (i : Fin r) :
    (indexedWord a b r h i).prod = 2 ^ a * 3 ^ b :=
  encode_product a b _

theorem indexedWord_injective (a b r : ℕ) (h : codeCount a b = r) :
    Function.Injective (indexedWord a b r h) :=
  (encode_injective a b).comp
    ((Fintype.equivFin (Code a b)).symm.injective.comp
      (finCongr ((code_card a b).trans h).symm).injective)

abbrev Block := Fin blockCount

def Tower : ℕ → Type
  | 0 => Unit
  | n + 1 => Block × Tower n

def towerFintype : (n : ℕ) → Fintype (Tower n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by
      letI := towerFintype n
      exact inferInstanceAs (Fintype (Block × Tower n))

instance (n : ℕ) : Fintype (Tower n) := towerFintype n

end CollessObstruction
