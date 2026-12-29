module

public import TemporalRefinement

@[expose] public section

open Finset TemporalRefinement
open scoped BigOperators Classical

namespace TemporalRefinementChallenge

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}
variable {F : Finset V} {i a : ℕ}
variable {plan : Plan}

theorem temporal_iff (hp : good P) : Feasible m P k ↔ Plays m P k := by
  exact TemporalRefinement.temporal_iff hp

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}
variable {F : Finset V} {i a : ℕ}
variable {plan : Plan}

theorem written_witness (hp : good P) (hs : Executes m P k plan) (hw : Written m P.taxa plan G) :
    valid m G P.taxa ∧ rank G ≤ k ∧ ∀ t ∈ P.rows, Displays G P.taxa t := by
  exact TemporalRefinement.written_witness hp hs hw

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}
variable {F : Finset V} {i a : ℕ}
variable {plan : Plan}

theorem shared_safe {m : Bool} {P : Profile} {x y k : ℕ} (hp : good P) (h : Shared P x y) :
    Feasible m P k ↔ Feasible m (restrict P x) k := by
  exact TemporalRefinement.shared_safe hp h

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {G : Graph} {p : ℕ → V} {v w : V} {J : Finset Arc}

theorem shortfall (h : Supports m P G p) : (sinks P (naturalLinks P G p)).card ≤ 5*rank G := by
  exact TemporalRefinement.Supports.shortfall h

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {G : Graph} {p : ℕ → V} {v w : V} {J : Finset Arc}

theorem sparse (h : Supports m P G p) : SparseCuts P (naturalLinks P G p) := by
  exact TemporalRefinement.Supports.sparse h

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {G : Graph} {p : ℕ → V} {v w : V} {J : Finset Arc}

theorem clean (h : Supports m P G p) : Clean P (naturalLinks P G p) := by
  exact TemporalRefinement.Supports.clean h

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem cross_bound (h : Tracks P E) (hr : Reduced P) (hs : SparseCuts P E) :
    (covers P \ E).card ≤ (sinks P E).card ^ 2 := by
  exact TemporalRefinement.cross_bound h hr hs

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem forced_loss (h : Tracks P E) (hr : Reduced P) :
    E.card ≤ (forced P).card + 2*(covers P \ E).card := by
  exact TemporalRefinement.forced_loss h hr

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem separated (P : Profile) (n : ℕ) (h : E.card ≤ n) :
    separate P n E ⊆ E ∧ SparseCuts P (separate P n E) ∧
      ∀ T, SparseCuts P T → E.card ≤ (separate P n E).card + 2*(E \ T).card := by
  exact TemporalRefinement.separated P n h

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem cut_reduces (h : Tracks P E) (hr : Reduced P) (ht : Tracks P T) (hc : Clean P T)
    (p : Dirty P E a b) (early : ∀ i j, Dirty P E i j → level P b ≤ level P j) :
    (defects P (E.filter fun e => e.2 ≠ b) \ T).card < (defects P E \ T).card := by
  exact TemporalRefinement.cut_reduces h hr ht hc p early

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem repair_ok (hr : Reduced P) (h : Tracks P E) (n : ℕ) (hh : E.card ≤ n) :
    repair P n E ⊆ E ∧ Clean P (repair P n E) ∧
      ∀ T, Tracks P T → Clean P T → E.card ≤ (repair P n E).card + (defects P E \ T).card := by
  exact TemporalRefinement.repair_ok hr h n hh

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem chart_exists (hr : Reduced P) : Chart P (chart P) (level P) := by
  exact TemporalRefinement.chart_exists hr

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem chart_size (hr : Reduced P) (hn : 2 ≤ P.taxa.card) (hf : Feasible m P k) :
    (chart P).card ≤ chartBound k := by
  exact TemporalRefinement.chart_size hr hn hf

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem near_count (S : Row) (f : ℕ → ℕ) (k : ℕ) : (nearEnds S f k).card ≤ S.card * (2*(k+1)) := by
  exact TemporalRefinement.near_count S f k

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem first_at_end (hp : good P) (hr : Reduced P) (h : Chart P S f)
    (hs : Plays m P k) (hn : 2 ≤ P.taxa.card) :
    ∃ x ∈ nearEnds S f k, ∃ D, Move m P x D ∧
      ∃ j, Plays m (restrict P x) j ∧ j + (D.card - 1) ≤ k := by
  exact TemporalRefinement.first_at_end hp hr h hs hn

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem extreme_hit (h : Chart P S f) (ha : A ∈ pieces S f x)
    (ht : t ∈ P.rows) (hy : y ∈ A) (hs : sib t x y) :
    sib t x (leastAt A f) ∨ sib t x (lastAt A f) := by
  exact TemporalRefinement.Chart.extreme_hit h ha ht hy hs

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

theorem unique_rise {R : Row} {u' : Selection} {W : Finset ℕ}
    (h : Chart P S f) (hp : good P) (hr : R ⊆ pieces S f x)
    (hg : ∀ A ∈ R, u' A ∈ A) (ht : t ∈ uncovered P x W R u') :
    (rising t x f R u').card ≤ 1 := by
  exact TemporalRefinement.Chart.unique_rise h hp hr hg ht

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {R : Row} {W : Finset ℕ} {p q : Selection}

theorem sweep_finds (hp : good P) (hr : Reduced P) (h : Chart P S f)
    (hs : R ⊆ pieces S f x) (hw : W ⊆ P.taxa.erase x)
    (hq : ∀ A ∈ R, q A ∈ A) (hits : ∀ t ∈ P.rows, hit t x (marks W R q))
    (hg : ∀ A ∈ R, p A ∈ A) (hle : ∀ A ∈ R, f (p A) ≤ f (q A))
    (k : ℕ) (hk : (∑ A ∈ R, (upper f A (p A)).card) < k) :
    ∃ D, sweep P x W R f k p = some D ∧ D ⊆ P.taxa.erase x ∧
      D.card ≤ W.card + R.card ∧ ∀ t ∈ P.rows, hit t x D := by
  exact TemporalRefinement.sweep_finds hp hr h hs hw hq hits hg hle k hk

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {R : Row} {W : Finset ℕ} {p q : Selection}

theorem menu_bound (V : Row) (k : ℕ) : (menus V k).card ≤ (V.card+1)^k := by
  exact TemporalRefinement.menu_bound V k

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {R : Row} {W : Finset ℕ} {p q : Selection}

theorem sweep_fuel (h : Chart P S f) (hR : R ∈ menus (pieces S f x) k) :
    (1 + ∑ A ∈ R, A.card) ≤ 1 + P.taxa.card := by
  exact TemporalRefinement.sweep_fuel h hR

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {R : Row} {W : Finset ℕ} {p q : Selection}

theorem trial_count (h : S.card ≤ chartBound k) (f : ℕ → ℕ) (x : ℕ) :
    (trials S f x k).card ≤ trialBound k := by
  exact TemporalRefinement.trial_count h f x

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {R : Row} {W : Finset ℕ} {p q : Selection}

theorem pattern (hp : good P) (hr : Reduced P) (h : Chart P S f) (hm : Move m P x D)
    (hd : D.card ≤ k+1) :
    ∃ E ∈ found P x S f k, Move m P x E ∧ E.card ≤ D.card := by
  exact TemporalRefinement.pattern hp hr h hm hd

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {R : Row} {W : Finset ℕ} {p q : Selection}

theorem cheapest_le (h : D ∈ S) : ∃ B ∈ cheapest S, B.card ≤ D.card := by
  exact TemporalRefinement.cheapest_le h

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {R : Row} {W : Finset ℕ} {p q : Selection}

theorem options_bound (h : S.card ≤ chartBound k) (m : Bool) (P : Profile) (f : ℕ → ℕ) :
    (options m P S f k).card ≤ rankFanout k := by
  exact TemporalRefinement.options_bound h m P f

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}
variable {R : Row} {W : Finset ℕ} {p q : Selection}

theorem rank_branch (hp : good P) (hr : Reduced P) (hn : 2 ≤ P.taxa.card)
    (h : Chart P S f) (hs : Plays m P k) :
    ∃ e ∈ options m P S f k, Plays m (restrict P e.1) (k - (e.2.card - 1)) := by
  exact TemporalRefinement.rank_branch hp hr hn h hs

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem rank_search (hp : good P) (m : Bool) (k : ℕ) :
    (plans m P.taxa.card P k).Nonempty ↔ Feasible m P k := by
  exact TemporalRefinement.rank_search hp m k

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem optimal_network (hp : good P) (ho : optimal m P k plan) (hw : Written m P.taxa plan G) :
    valid m G P.taxa ∧ (∀ t ∈ P.rows, Displays G P.taxa t) ∧ rank G ≤ k ∧
      ∀ r, Feasible m P r → rank G ≤ r := by
  exact TemporalRefinement.optimal_network hp ho hw

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem rank_work (m : Bool) (P : Profile) (k : ℕ) :
    workload m P k ≤ P.taxa.card * workBound k := by
  exact TemporalRefinement.rank_work m P k

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem rank_construction (m : Bool) (P : Profile) (k : ℕ) (hp : good P) :
    workload m P k ≤ P.taxa.card * workBound k ∧
    ((∃ s, optimal m P k s) ↔ Feasible m P k) ∧
    ∀ s, optimal m P k s → (∃ G, Written m P.taxa s G) ∧ ∀ G, Written m P.taxa s G →
      valid m G P.taxa ∧ (∀ t ∈ P.rows, Displays G P.taxa t) ∧ rank G ≤ k ∧
      ∀ r, Feasible m P r → rank G ≤ r := by
  exact TemporalRefinement.rank_construction m P k hp

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem total_le (m : Bool) (P : Profile) (k : ℕ) :
    total m P k ≤ (P.taxa.card * workBound k) * nodeCost P.taxa.card k := by
  exact TemporalRefinement.total_le m P k

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem work_prim : Primrec workBound := by
  exact TemporalRefinement.work_prim

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem trial_prim : Primrec trialBound := by
  exact TemporalRefinement.trial_prim

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem resources_le (m : Bool) (P : Profile) (k j c : ℕ) (hj : k ≤ j) :
    resources m P k ^ c ≤ factor c j * ((encode P k).length + 1)^(2*c) := by
  exact TemporalRefinement.resources_le m P k j c hj

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem trial_power (k : ℕ) : trialBound k ≤ (k+2)^(14*(k+1)) := by
  exact TemporalRefinement.trial_power k

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem work_power (k : ℕ) : workBound k ≤ (k+2)^(8*(k+1)) := by
  exact TemporalRefinement.work_power k

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem total_power (m : Bool) (P : Profile) (k : ℕ) :
    total m P k ≤ (P.taxa.card+1)^3 * (k+2)^(22*(k+1)) := by
  exact TemporalRefinement.total_power m P k

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem factor_power (c k : ℕ) : factor c k ≤ (k+2)^(24*(k+1)*c) := by
  exact TemporalRefinement.factor_power c k

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem tape_bound (m : Bool) (compile : Compiles m) (parameter : Profile → ℕ → ℕ)
    (hle : ∀ P k, k ≤ parameter P k) : FPTBuild m parameter := by
  exact TemporalRefinement.tape_bound m compile parameter hle

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem binary_oracle (m : Bool) (compile : Compiles m) : FPTOn m (fun P _ => allBinary P) := by
  exact TemporalRefinement.binary_oracle m compile

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem fpt_resolutions (m : Bool) (compile : Compiles m) :
    FPTBuild m (fun P k => k + resolutionBound P) := by
  exact TemporalRefinement.fpt_resolutions m compile

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem fpt_depth (m : Bool) (compile : Compiles m) :
    FPTBuild m (fun P k => k + maxDegree P + maxDepth P) := by
  exact TemporalRefinement.fpt_depth m compile

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

theorem marker_sets (hp : good P) (h : Plays m P k) :
    ∃ A : Finset ℕ, A.card ≤ 3*k ∧ ∀ t ∈ P.rows, ∃ B ⊆ A, B.card ≤ 2*k ∧ Marked P t B := by
  exact TemporalRefinement.marker_sets hp h

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}

theorem bottom_cap {m : Bool} {P : Profile} {t : Row} {k : ℕ}
    (hp : good P) (hn : 2 ≤ P.taxa.card) (hr : Reduced P) (ht : t ∈ P.rows) (hf : Feasible m P k) :
    (bottoms P.taxa t).card ≤ 2*k := by
  exact TemporalRefinement.bottom_cap hp hn hr ht hf

end

section



theorem bottom_below {X : Finset ℕ} {t : Row} {C : Finset ℕ}
    (hX : X.Nonempty) (ht : ∀ D ∈ t, 2 ≤ D.card)
    (hc : C ∈ hierarchy X t) (hsize : 2 ≤ C.card) :
    ∃ B ∈ bottoms X t, B ⊆ C := by
  exact TemporalRefinement.bottom_below hX ht hc hsize

end

section



theorem polytomy_cap {X : Finset ℕ} {t : Row} (hp : good ⟨X,{t}⟩) :
    (polytomies X t).card ≤ (bottoms X t).card * depth X t := by
  exact TemporalRefinement.polytomy_cap hp

end

section



theorem depth_bound_from_bottom_cap {X : Finset ℕ} {t : Row} {k : ℕ}
    (hp : good ⟨X,{t}⟩) (hb : (bottoms X t).card ≤ 2*k) :
    (polytomies X t).card ≤ 2*k*depth X t := by
  exact TemporalRefinement.depth_bound_from_bottom_cap hp hb

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

theorem width_degree (hp : good P) (hn : 2 ≤ P.taxa.card) : Width P (maxDegree P) := by
  exact TemporalRefinement.width_degree hp hn

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

theorem width_binary (hp : good P) (hb : allBinary P) : Width P 2 := by
  exact TemporalRefinement.width_binary hp hb

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

theorem width_resolutions (P : Profile) (hp : good P) :
    Width {P with rows := maximalRows P} (max 2 (resolutionBound P + 1)) := by
  exact TemporalRefinement.width_resolutions P hp

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

theorem trace_groups (hp : good P) (hr : Reduced P) (hn : 2 ≤ P.taxa.card)
    (hf : Feasible m P k) (hs : Plays m P k) :
    ∃ U A, Traced P U A ∧ U.card ≤ 2^k ∧ A.card ≤ 3*k := by
  exact TemporalRefinement.trace_groups hp hr hn hf hs

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

theorem first_local (hp : TemporalRefinement.good P) (hr : Reduced P) (hs : Plays m P k)
    (hn : 2 ≤ P.taxa.card) :
    ∃ x ∈ candidates P k, ∃ D ⊆ mates P x, Move m P x D ∧
      ∃ j, Plays m (restrict P x) j ∧ j + (D.card - 1) ≤ k := by
  exact TemporalRefinement.first_local hp hr hs hn

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {U : Finset Row} {A : Finset ℕ} {d : ℕ}

theorem branching_bound (hp : good P) (hr : Reduced P) (hn : 2 ≤ P.taxa.card)
    (hf : Feasible m P k) (hs : Plays m P k) (hw : Width P d) :
    (branches m P k).card ≤ branching k d := by
  exact TemporalRefinement.branching_bound hp hr hn hf hs hw

end

section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem parent_choice_bound {ι : Type*} (R : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ R, 1 ≤ d i) :
    (∏ i ∈ R, d i) ≤ 2^(∑ i ∈ R, (d i-1)) := by
  exact TemporalRefinement.parent_choice_bound R d hd

end

section



theorem switching_count_valid {binary : Bool} {N : Graph} {X : Finset ℕ}
    (hv : valid binary N X) : (allSwitchings N).card ≤ 2^(rank N) := by
  exact TemporalRefinement.switching_count_valid hv

end

section



theorem switching_cover_bound {binary : Bool} {P : Profile} {k : ℕ} {N : Graph}
    (hv : valid binary N P.taxa) (hk : rank N ≤ k)
    (hdisplay : ∀ t ∈ P.rows, Displays N P.taxa t) :
    ∃ R : Finset Row, R.card ≤ 2^k ∧ ∀ t ∈ P.rows, ∃ C ∈ R, t ⊆ C := by
  exact TemporalRefinement.switching_cover_bound hv hk hdisplay

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

theorem switching_binary (hg : Fits m G X q) (ha : switching G A) :
    (trees G A X q).card = X.card - 2 := by
  exact TemporalRefinement.switching_binary hg ha

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

theorem switching_resolution (hg : valid m G X) (ha : switching G A)
    (h : t ⊆ clades G A X) : clades G A X ∈ resolutions X t := by
  exact TemporalRefinement.switching_resolution hg ha h

end

section



theorem search_nodes_eq_sum (R d : ℕ) :
    searchNodes R d = ∑ i ∈ Finset.range (d+1), R^i := by
  exact TemporalRefinement.search_nodes_eq_sum R d

end

section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem bounded_choice_certificate (rows : Finset α) (choices : α → Finset β)
    (Valid : Finset β → Prop) (bound R : ℕ) (hR : ∀ r ∈ rows, (choices r).card ≤ R)
    (h0 : Valid ∅)
    (hno : ¬ ∃ W, Valid W ∧ W.card ≤ bound ∧ ∀ r ∈ rows, Covered choices W r) :
    ∃ S ⊆ rows, S.Nonempty ∧ S.card ≤ searchNodes R bound ∧
      ¬ ∃ W, Valid W ∧ W.card ≤ bound ∧ ∀ r ∈ S, Covered choices W r := by
  exact TemporalRefinement.bounded_choice_certificate rows choices Valid bound R hR h0 hno

end

section



theorem profile_certificate_from_lists {binary : Bool} (P : Profile) (k R : ℕ)
    (choices : Row → Finset Row) (hbound : ∀ t ∈ P.rows, (choices t).card ≤ R)
    (hrefines : ∀ t ∈ P.rows, ∀ u ∈ choices t, t ⊆ u)
    (hrecovers : ∀ N, valid binary N P.taxa → rank N ≤ k → ∀ t ∈ P.rows,
      Displays N P.taxa t → ∃ u ∈ choices t, switchingRows N P.taxa u)
    (h0 : ∃ N, valid binary N P.taxa ∧ rank N ≤ k)
    (hbad : ¬ Feasible binary P k) :
    ∃ S ⊆ P.rows, S.Nonempty ∧ S.card ≤ searchNodes R (2^k) ∧
      ¬ Feasible binary { P with rows := S } k := by
  exact TemporalRefinement.profile_certificate_from_lists P k R choices hbound hrefines hrecovers h0 hbad

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}
variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

theorem certificate {m : Bool} {P : Profile} {k R : ℕ} (hp : good P) (hr : resolutionBound P ≤ R)
    (h : ¬ Feasible m P k) :
    ∃ S ⊆ P.rows, S.Nonempty ∧ S.card ≤ (Finset.range (2^k+1)).sum (fun i => R^i) ∧
      ¬ Feasible m { P with rows := S } k := by
  exact TemporalRefinement.certificate hp hr h

end

section



theorem star_center_cover_card {m : ℕ} (D : Finset (Option (Fin m))) (h : StarCover none D) :
    m ≤ D.card := by
  exact TemporalRefinement.star_center_cover_card D h

end

section



theorem star_donor_cover_card {m : ℕ} (hm : 2 ≤ m) (j : Fin m)
    (D : Finset (Option (Fin m))) (h : StarCover (some j) D) :
    3 ≤ D.card := by
  exact TemporalRefinement.star_donor_cover_card hm j D h

end

section



theorem star_donor_cover_three {m : ℕ} {j a b : Fin m}
    (ha : a ≠ j) (hb : b ≠ j) (hab : a ≠ b) :
    StarCover (some j) {none, some a, some b} := by
  exact TemporalRefinement.star_donor_cover_three ha hb hab

end

section



theorem star_first_pick_exceeds_binary_cap {m : ℕ} (hm : 3 ≤ m)
    (pick : Option (Fin m)) (D : Finset (Option (Fin m))) (h : StarCover pick D) :
    2 < D.card := by
  exact TemporalRefinement.star_first_pick_exceeds_binary_cap hm pick D h

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

theorem star_optimum {m : ℕ} (hm : 2 ≤ m) :
    Feasible false (starProfile m) (m-1) ∧ ∀ k, Feasible false (starProfile m) k → m-1 ≤ k := by
  exact TemporalRefinement.star_optimum hm

end

section

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

theorem star_binary_obstruction {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    ¬ Feasible true (starProfile m) k := by
  exact TemporalRefinement.star_binary_obstruction hm k

end

end TemporalRefinementChallenge
