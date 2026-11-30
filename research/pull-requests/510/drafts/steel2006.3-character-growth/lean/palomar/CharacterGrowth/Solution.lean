import Mathlib

namespace CharacterGrowth

def UniqueMP {Tree : Type*} (score : Tree → ℕ) (T : Tree) : Prop :=
  ∀ U : Tree, U ≠ T → score T < score U

theorem row_bound {X Tree : Type*} [DecidableEq X] {k r : ℕ}
    (S : Finset X) (row : X → (Fin k → Fin r))
    (score : Tree → ℕ) (T : Tree) (swap : X → X → Tree → Tree)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → swap x y T ≠ T)
    (hinv : ∀ x y, row x = row y → score (swap x y T) = score T)
    (hu : UniqueMP score T) :
    S.card ≤ r ^ k := by
  classical
  let f : ↥S → Fin k → Fin r := fun x => row x.val
  have hf : Function.Injective f := by
    intro x y h
    by_contra hn
    have hv : x.val ≠ y.val := fun he => hn (Subtype.ext he)
    have ht := hsep x.val x.property y.val y.property hv
    have hs : score T < score (swap x.val y.val T) := hu _ ht
    have he : score (swap x.val y.val T) = score T :=
      hinv x.val y.val h
    exact (ne_of_lt hs) he.symm
  have hc := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_fun] using hc

theorem cherry_row_bound {X Tree : Type*} [DecidableEq X] {k r n c : ℕ}
    (S : Finset X) (row : X → (Fin k → Fin r))
    (score : Tree → ℕ) (T : Tree) (swap : X → X → Tree → Tree)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → swap x y T ≠ T)
    (hinv : ∀ x y, row x = row y → score (swap x y T) = score T)
    (hu : UniqueMP score T) (hcard : S.card = n - c) :
    n - c ≤ r ^ k := by
  rw [← hcard]
  exact row_bound S row score T swap hsep hinv hu

theorem convex_budget {E Tree : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (T : Tree) (alt : E → Tree) (P : Tree → Prop)
    (changes : Fin k → Finset E) (b : Fin k → ℕ)
    (halt : ∀ e, alt e ≠ T)
    (hpres : ∀ e, (∀ i, e ∉ changes i) → P (alt e))
    (hu : ∀ U, P U → U = T)
    (hb : ∀ i, (changes i).card ≤ b i) :
    Fintype.card E ≤ ∑ i, b i := by
  classical
  have hcover : ∀ e : E, ∃ i, e ∈ changes i := by
    intro e
    by_contra h
    exact halt e (hu _ (hpres e (fun i hi => h ⟨i, hi⟩)))
  choose pick hpick using hcover
  let f : E → (Σ i : Fin k, ↥(changes i)) :=
    fun e => ⟨pick e, ⟨e, hpick e⟩⟩
  have hf : Function.Injective f := by
    intro e e' h
    exact congrArg (fun p : Σ i : Fin k, ↥(changes i) => (p.2 : E)) h
  calc
    Fintype.card E ≤ Fintype.card (Σ i : Fin k, ↥(changes i)) :=
      Fintype.card_le_of_injective f hf
    _ = ∑ i : Fin k, (changes i).card := by simp [Fintype.card_sigma]
    _ ≤ ∑ i : Fin k, b i := Finset.sum_le_sum (fun i _ => hb i)

theorem uniform_convex_budget {E Tree : Type*} [Fintype E] [DecidableEq E]
    {k r n : ℕ} (T : Tree) (alt : E → Tree) (P : Tree → Prop)
    (changes : Fin k → Finset E)
    (halt : ∀ e, alt e ≠ T)
    (hpres : ∀ e, (∀ i, e ∉ changes i) → P (alt e))
    (hu : ∀ U, P U → U = T)
    (hb : ∀ i, (changes i).card ≤ r - 1)
    (hcard : Fintype.card E = n - 3) :
    n - 3 ≤ k * (r - 1) := by
  rw [← hcard]
  have h := convex_budget T alt P changes (fun _ => r - 1) halt hpres hu hb
  simpa using h

theorem split_defines {Tree Split : Type*} [DecidableEq Split]
    (splits : Tree → Finset Split) (hinj : Function.Injective splits)
    (hcard : ∀ U V : Tree, (splits U).card = (splits V).card)
    (T U : Tree) (h : splits T ⊆ splits U) : U = T := by
  have he : splits T = splits U :=
    Finset.eq_of_subset_of_card_le h (le_of_eq (hcard U T))
  exact hinj he.symm

end CharacterGrowth
