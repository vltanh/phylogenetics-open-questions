module
public import LinearQuartets.WitnessMain

@[expose] public section
namespace LinearQuartets
set_option autoImplicit false

/-- Filling every hole from a clean five-scope is a correct recognition
reduction for arbitrary input topology values, without a local promise. -/
theorem clean_forced_fill_correct {n : ℕ} (P : PartialSystem n) (Q : System n)
    (hf : CleanForcedFill P Q) :
    (∃ R : System n, TreeLike R ∧ Extends R P) ↔ TreeLike Q := by
  constructor
  · rintro ⟨R,hR,heR⟩
    have hQR : Q = R := by
      funext c
      cases hp : P c with
      | some v => exact (hf.1 c v hp).trans (heR c v hp).symm
      | none =>
          obtain ⟨e,d,W,hclean,hd,hW,heW,hvalue⟩ := hf.2 c hp
          have heq := local_five_unique (partialPull P e) hclean W (pull R e)
            hW (pull_treeLike R e hR) heW (pull_extends R P e heR)
          rw [hvalue,heq]
          simpa only [pull,hd]
    simpa only [hQR] using hR
  · intro hQ
    exact ⟨Q,hQ,hf.1⟩

end LinearQuartets
