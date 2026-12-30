module
public import Ambiguity

@[expose] public section
namespace NetworkDistances

/-- An observation may omit interior lengths. Both ends are sampled within ε,
and every returned value lies between the two outer error bounds. -/
def Fits (S : Set ℝ) (lo hi : ℕ) (ε:ℝ) :=
  (∀ z∈S, (lo:ℝ)-ε≤z ∧ z≤(hi:ℝ)+ε) ∧
  (∃ z∈S, z≤(lo:ℝ)+ε) ∧ (∃ z∈S, (hi:ℝ)-ε≤z)

theorem natural_gap (a b:ℕ) (e f:ℝ) (gap:e+f<1)
    (lo : (a:ℝ)-e≤(b:ℝ)+f) (up : (b:ℝ)-f≤(a:ℝ)+e) : a=b := by
  rcases lt_trichotomy a b with l|eq|g
  · have step : (a:ℝ)+1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt l
    linarith
  · exact eq
  · have step : (b:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt g
    linarith

theorem same_ends {S:Set ℝ} {a b c d:ℕ} {e f:ℝ} (gap:e+f<1)
    (first:Fits S a b e) (second:Fits S c d f) : a=c ∧ b=d := by
  obtain ⟨one,⟨la,laS,lowA⟩,⟨hb,hbS,highB⟩⟩ := first
  obtain ⟨two,⟨lc,lcS,lowC⟩,⟨hd,hdS,highD⟩⟩ := second
  exact ⟨natural_gap _ _ _ _ gap ((one _ lcS).1.trans lowC) ((two _ laS).1.trans lowA),
    natural_gap _ _ _ _ gap (highB.trans (two _ hbS).2) (highD.trans (one _ hdS).2)⟩

/-- Transfer an endpoint identification theorem to arbitrarily thinned, noisy
sets of reported lengths. The external network identification input is explicit. -/
theorem robust_identification {Model I:Type*} (R:Model→Model→Prop)
    (low high:Model→I→ℕ) (identify:∀a b,(∀i,low a i=low b i ∧ high a i=high b i)→R a b)
    (O:I→Set ℝ) {a b:Model} {e f:ℝ} (gap:e+f<1)
    (fitsA:∀i,Fits (O i) (low a i) (high a i) e)
    (fitsB:∀i,Fits (O i) (low b i) (high b i) f) : R a b :=
  identify a b (fun i => same_ends gap (fitsA i) (fitsB i))

theorem exact_identification {Model I:Type*} (R:Model→Model→Prop) (S:Model→I→Set ℕ)
    (low high:Model→I→ℕ) (lo:∀ a i,Extreme .low (S a i) (low a i))
    (hi:∀ a i,Extreme .high (S a i) (high a i))
    (identify:∀a b,(∀i,low a i=low b i ∧ high a i=high b i)→R a b)
    {a b:Model} (obs:∀i,S a i=S b i) : R a b := by
  apply identify
  exact fun i => ⟨extreme_unique (obs i ▸ lo a i) (lo b i),extreme_unique (obs i ▸ hi a i) (hi b i)⟩

private def evenWord : Word 1 := (.balanced,())
private def shortWord : Word 1 := (.leftBud,())

/-- At noise radius one half a single set of reports can fit two distinct
three-taxon networks, even with every maximum measured exactly. -/
theorem half_sharp : ∃ (w e:Word 1) (O:Option (Mark 1)→Option (Mark 1)→Set ℝ),
    ¬LabelIso 1 w e ∧ ∀i j,
      Fits (O i j) (distance .low 1 w i j) (distance .high 1 w i j) (1/2) ∧
      Fits (O i j) (distance .low 1 e i j) (distance .high 1 e i j) (1/2) := by
  let lo := distance .low 1 evenWord
  let low := distance .low 1 shortWord
  let hi := distance .high 1 evenWord
  let mid := fun i j => ((lo i j:ℝ)+(low i j:ℝ))/2
  refine ⟨evenWord,shortWord,fun i j=>{mid i j,(hi i j:ℝ)},?_,?_⟩
  · rw [iso_iff];intro eq; have impossible := congrArg (fun x : Shape×Unit => x.1) eq;contradiction
  intro i j
  have cert : ∀ i j:Option (Mark 1),
      distance .low 1 evenWord i j ≤ distance .low 1 shortWord i j+1 ∧
      distance .low 1 shortWord i j ≤ distance .low 1 evenWord i j+1 ∧
      distance .low 1 evenWord i j ≤ distance .high 1 evenWord i j ∧
      distance .low 1 shortWord i j ≤ distance .high 1 evenWord i j := by decide +kernel
  obtain ⟨a,b,c,d⟩ := cert i j
  have a' : (lo i j:ℝ)≤(low i j:ℝ)+1 := by exact_mod_cast a
  have b' : (low i j:ℝ)≤(lo i j:ℝ)+1 := by exact_mod_cast b
  have c' : (lo i j:ℝ)≤hi i j := by exact_mod_cast c
  have d' : (low i j:ℝ)≤hi i j := by exact_mod_cast d
  rw [←same_longest 1 evenWord shortWord i j]
  change Fits _ (lo i j) (hi i j) _ ∧ Fits _ (low i j) (hi i j) _
  constructor <;> refine ⟨?_,⟨mid i j,by simp,?_⟩,⟨(hi i j:ℝ),by simp,?_⟩⟩
  all_goals try linarith
  all_goals try (dsimp only [mid];linarith)
  all_goals
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|one
    · dsimp only [mid];constructor <;> linarith
    · obtain rfl := Set.mem_singleton_iff.mp one
      constructor <;> linarith

end NetworkDistances
