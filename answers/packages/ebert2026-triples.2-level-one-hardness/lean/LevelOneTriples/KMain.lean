module

public import LevelOneTriples.KReductions
public import LevelOneTriples.KWitness

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

/-- `thm:fixed` -/
theorem fixed_level_normal (k n : ℕ) (clauses : List Clause) (hk : 2 ≤ k)
    (h : Valid n clauses) :
    Satisfiable clauses ↔ ∃ G, Binary G (kInstance k n clauses).taxa ∧ Normal G ∧
      KGlobal G k ∧ LevelAtMost G k ∧ (∀ ℓ, LevelAtMost G ℓ → k ≤ ℓ) ∧
      Agrees G (kInstance k n clauses) := by
  constructor
  · intro hs
    obtain ⟨m,hm⟩ := (encode_equivalence n clauses h).mp hs
    obtain ⟨G,hb,hn,hr,hg,hord⟩ := k_witness k hk _ _ (encode_auxiliary h hm)
    exact ⟨G,hb,hn,hr,global_level _ _ _ hb.1.1 hr,
      fun ℓ hl => forcing_lower _ _ _ _ ℓ hk hb.1.1 hl hg,
      (k_agree G k n clauses).mpr ⟨hg,ordered_forbiddens G n clauses h m hm hord⟩⟩
  rintro ⟨G,hg,_,_,hl,_,ha⟩
  exact fixed_level_reverse k n clauses hk h G hg.1.1 hl ha

/-- `thm:fixed` -/
theorem fixed_level_correct (k n : ℕ) (clauses : List Clause) (hk : 2 ≤ k)
    (h : Valid n clauses) :
    Satisfiable clauses ↔ ∃ G, Rooted G (kInstance k n clauses).taxa ∧
      LevelAtMost G k ∧ Agrees G (kInstance k n clauses) := by
  constructor
  · intro hs
    obtain ⟨G,hb,_,_,hl,_,ha⟩ := (fixed_level_normal k n clauses hk h).mp hs
    exact ⟨G,hb.1.1,hl,ha⟩
  rintro ⟨G,hg,hl,ha⟩
  exact fixed_level_reverse k n clauses hk h G hg hl ha

end LevelOneTriples
