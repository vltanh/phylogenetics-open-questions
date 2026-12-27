module
public import RFOrder.Time
@[expose] public noncomputable section
namespace RFOrder
open Finset Relation

abbrev Node := Fin 9
abbrev Taxon := Fin 4

def edge (b : Bool) (x y : Node) : Bool :=
  (x == 0 && (y == 1 || y == 2)) ||
  (x == 1 && (y == 3 || y == 5)) ||
  (x == 2 && (y == 3 || y == 6)) ||
  (x == 3 && (y == 4 || y == 7)) ||
  (x == 4 && y == 8) ||
  (x == (if b then 2 else 1) && y == 4)

def label (i : Taxon) : Node := ⟨5+i.val,by omega⟩

def stamp (x : Node) : ℕ := if x = 0 then 0 else if x.val < 5 then 1 else 2

lemma forward : ∀ b x y, edge b x y = true → x < y := by decide

lemma sink : ∀ b i y, edge b (label i) y ≠ true := by decide

lemma pathUp (b : Bool) (x y : Node)
    (p : ReflTransGen (fun a c => edge b a c = true) x y) : x ≤ y := by
  induction p with
  | refl => exact le_rfl
  | tail _ last ih => exact ih.trans (forward b _ _ last).le

def sample (b : Bool) : Net Node Taxon where
  arc x y := edge b x y = true
  tip := label
  proper x y h := (forward b x y h).ne
  anti x y p q := le_antisymm (pathUp b x y p) (pathUp b y x q)
  terminal i y p := by
    induction p with
    | refl => rfl
    | tail _ last ih =>
      subst_vars
      exact False.elim (sink b i _ last)

lemma parents (b : Bool) (x : Node) : hybrid (sample b) x ↔ x = 3 ∨ x = 4 := by
  have h : ∀ c y, (∃ u v, edge c u y = true ∧ edge c v y = true ∧ u ≠ v) ↔
      y = 3 ∨ y = 4 := by decide
  exact h b x

lemma rootSample (b : Bool) : rooted (sample b) := by
  have pred : ∀ c y, y ≠ 0 → ∃ x, edge c x y = true := by decide
  refine ⟨0,?_⟩
  have go : ∀ n (v : Node), v.val < n → reach (sample b) 0 v := by
    intro n
    induction n with
    | zero => intro v h; omega
    | succ n ih =>
      intro v h
      by_cases hv : v = 0
      · rw [hv]; exact .refl
      obtain ⟨x,hx⟩ := pred b v hv
      have : x.val < v.val := forward b x v hx
      exact (ih x (by omega)).tail hx
  exact fun v => go 9 v v.isLt

lemma tcSample (b : Bool) : treeChild (sample b) := by
  have step : ∀ c x, (∃ i, label i = x) ∨ ∃ y, edge c x y = true ∧ ¬(y = 3 ∨ y = 4) :=
    by decide
  intro x
  rcases step b x with h|⟨y,h,ne⟩
  · exact .inl h
  exact .inr ⟨y,h,fun bad => ne ((parents b y).mp bad)⟩

lemma reducedSample (b : Bool) : reduced (sample b) := by
  have h : ∀ c x, (∃ u v, edge c x u = true ∧ edge c x v = true ∧ u ≠ v) ∨
      (∀ u, edge c x u ≠ true) ∨ x = 3 ∨ x = 4 := by decide
  rintro x ⟨y,hy,uniq⟩ par
  rcases h b x with ⟨u,v,hu,hv,ne⟩|none|both
  · exact ne ((uniq u hu).trans (uniq v hv).symm)
  · exact none y hy
  obtain ⟨u,v,hu,hv,ne⟩ := (parents b x).mpr both
  exact ne (par u v hu hv)

lemma clockSample (b : Bool) : timeLaw (sample b) stamp := by
  have h : ∀ c x y, edge c x y = true →
      ((y = 3 ∨ y = 4) → stamp x = stamp y) ∧
      (¬(y = 3 ∨ y = 4) → stamp x < stamp y) := by decide
  intro x y hy
  rw [parents]
  exact h b x y hy

lemma binaryIn (b : Bool) : twoParents (sample b) := by
  have h : ∀ c x, x = 3 ∨ x = 4 →
      ∃ u v, u ≠ v ∧ ∀ z, edge c z x = true ↔ z = u ∨ z = v := by decide
  intro x hx
  exact h b x ((parents b x).mp hx)

lemma degSample (b : Bool) : cap (sample b) 2 := by
  have h : ∀ c x, x = 3 ∨ x = 4 →
      ∃ u v, ∀ z, edge c x z = true → z = u ∨ z = v := by decide
  intro x hx s hs
  obtain ⟨u,v,all⟩ := h b x ((parents b x).mp hx)
  have sub : s ⊆ ({u,v} : Finset Node) := by
    intro z hz
    exact mem_insert.mpr ((all z (hs z hz)).imp_right mem_singleton.mpr)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

lemma member (b : Bool) : family (sample b) 2 := by
  have h : ∀ i j, label i = label j → i = j := by decide
  exact ⟨rootSample b,fun _ _ => h _ _,reducedSample b,tcSample b,⟨stamp,clockSample b⟩,degSample b⟩

end RFOrder
