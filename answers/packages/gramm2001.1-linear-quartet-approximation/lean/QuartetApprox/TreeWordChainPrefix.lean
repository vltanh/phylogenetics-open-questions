module
public import QuartetApprox.TreeWordChain
@[expose] public section
namespace QuartetApprox.WordProgram

theorem runs_family {K : Nat} {I : Type} {Q : I → Type} (P : ∀ i,WordProgram K (Q i))
    (i : I) (fuel : Nat) (r : RegisterFile K) (post : RegisterFile K → Prop)
    (he : (P i).Runs fuel r post) : (family P i).Runs fuel r post := by
  obtain ⟨final,he,hpost⟩ := he
  have hm := family_eval P i fuel ⟨(P i).start,r⟩
  rw [he,Option.map_some] at hm
  exact ⟨final.mapState (Sigma.mk i),by simpa only [family,WordConfig.mapState] using hm,hpost⟩

/-- A fixed finite instruction chain may use the actual processed done
in its invariant. This records real accumulated-output bounds without
postulating executions on unreachable semantic states. -/
theorem chain_runs_from {K : Nat} {A Q : Type} (P : A → WordProgram K Q)
    (whole : List A) (Code : List A → RegisterFile K → Prop) (budget : Nat)
    (step : ∀ done a suffix,whole=done++a::suffix → ∀ r,Code done r →
      (P a).Runs budget r (Code (done++[a])))
    (remaining done : List A) (eq : whole=done++remaining)
    (r : RegisterFile K) (code : Code done r) :
    (chain P remaining).Runs (remaining.length*(budget+1)+1) r (Code whole) := by
  induction remaining generalizing done r with
  | nil =>
    have heq : whole=done := by simpa only [List.append_nil] using eq
    rw [heq]
    exact ⟨⟨(),r⟩,rfl,code⟩
  | cons a remaining ih =>
    have ha := step done a remaining eq r code
    have heq : whole=(done++[a])++remaining := by simpa only [List.append_assoc,List.singleton_append] using eq
    have hh := runs_sequence (P a) (chain P remaining) budget (remaining.length*(budget+1)+1) r (Code whole)
      (ha.post (fun out hc => ih (done++[a]) heq out hc))
    simpa only [chain,List.length_cons,ChainControl,
      show (remaining.length+1)*(budget+1)+1=budget+(remaining.length*(budget+1)+1)+1 by ring] using hh

theorem chain_runs_prefix {K : Nat} {A Q : Type} (P : A → WordProgram K Q)
    (whole : List A) (Code : List A → RegisterFile K → Prop) (budget : Nat)
    (step : ∀ done a suffix,whole=done++a::suffix → ∀ r,Code done r →
      (P a).Runs budget r (Code (done++[a])))
    (r : RegisterFile K) (code : Code [] r) :
    (chain P whole).Runs (whole.length*(budget+1)+1) r (Code whole) :=
  chain_runs_from P whole Code budget step whole [] (by simp) r code

end QuartetApprox.WordProgram
