module
public import LinearQuartets.Main

@[expose] public section
namespace LinearQuartets
set_option autoImplicit false

/-- The fill-and-recognize algorithm: any locally forced filling is compatible
if and only if the original partial table is compatible. -/
theorem forced_fill_correct {n : ℕ} (P : PartialSystem n) (hP : LinearHoles P)
    (Q : System n) (hf : ForcedFill P Q) :
    (∃ R : System n, TreeLike R ∧ Extends R P) ↔ TreeLike Q := by
  constructor
  · rintro ⟨R,hR,heR⟩
    have hQR : Q = R := by
      funext c
      cases hp : P c with
      | some v => exact (hf.1 c v hp).trans (heR c v hp).symm
      | none =>
        obtain ⟨e,d,W,hd,hW,heW,hvalue⟩ := hf.2 c hp
        have hu : ∀ a b : Cell 5, partialPull P e a = none →
            partialPull P e b = none → a = b := by
          intro a b ha hb
          have hh := holes_unique_in_scope P hP e (by decide)
            (a.trans e) (b.trans e) (taxa_trans_subset a e) (taxa_trans_subset b e) ha hb
          ext i
          exact e.injective (congrArg (fun f : Cell n => f i) hh)
        have heq := local_five_unique (partialPull P e) hu W (pull R e)
          hW (pull_treeLike R e hR) heW (pull_extends R P e heR)
        rw [hvalue,heq]
        simpa only [pull,hd]
    simpa only [hQR] using hR
  · intro hQ
    exact ⟨Q,hQ,hf.1⟩

/-- Failure of any local extension is a valid rejection certificate. -/
theorem no_local_extension {k n : ℕ} (P : PartialSystem n) (e : Scope k n)
    (h : ¬ LocalExtension P e) : ¬ ∃ Q : System n, TreeLike Q ∧ Extends Q P := by
  rintro ⟨Q,hQ,heQ⟩
  exact h ⟨pull Q e,pull_treeLike Q e hQ,pull_extends Q P e heQ⟩

end LinearQuartets
