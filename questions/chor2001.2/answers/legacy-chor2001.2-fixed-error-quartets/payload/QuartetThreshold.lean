module

public import Mathlib.Tactic

@[expose] public section

namespace QuartetThreshold

/-- A request on a pair of nonanchor taxa in the weak order along the anchor path. -/
inductive Request where | before | after | tied
  deriving DecidableEq, Fintype

def holds [LinearOrder β] (r : Request) (x y : β) : Prop :=
  match r with
  | .before => x < y
  | .after => y < x
  | .tied => x = y

instance [LinearOrder β] (r : Request) (x y : β) : Decidable (holds r x y) := by
  cases r <;> simp only [holds] <;> infer_instance

theorem unique_request [LinearOrder β] (x y : β) : ∃! r, holds r x y := by
  rcases lt_trichotomy x y with h | h | h
  · exact ⟨.before, h, fun r hr => by cases r <;> simp_all [holds]; order⟩
  · exact ⟨.tied, h, fun r hr => by cases r <;> simp_all [holds]⟩
  · exact ⟨.after, h, fun r hr => by cases r <;> simp_all [holds]; order⟩

/-- One rooted point-pair per source vertex in Karp's vertex-cover ordering gadget. -/
inductive Part where | input | output
  deriving DecidableEq, Fintype

/-- If the two vertex requests and the two cross requests of an undirected edge all
hold, they would give a strict cycle. This supplies the reverse cover direction. -/
theorem edge_requires_violation [Preorder β] (ui uo vi vo : β) :
    ¬ (ui < uo ∧ vi < vo ∧ uo < vi ∧ vo < ui) := by
  rintro ⟨hu, hv, huv, hvu⟩
  exact (lt_irrefl ui) (((hu.trans huv).trans hv).trans hvu)

/-- A vertex cover gives a four-tier ordering: output of a covered vertex, input
of an uncovered one, output of an uncovered one, then input of a covered vertex. -/
def tier (covered : Bool) (p : Part) : ℕ :=
  match covered, p with
  | true, .output => 0
  | false, .input => 1
  | false, .output => 2
  | true, .input => 3

theorem own_tier (c : Bool) : (tier c .input < tier c .output) ↔ c = false := by
  cases c <;> decide

theorem cross_tier (a b : Bool) (covered : a = true ∨ b = true) :
    tier a .output < tier b .input ∧ tier b .output < tier a .input := by
  cases a <;> cases b <;> simp_all [tier]

/-- A strict request in the split-vertex reduction, tagged by its owner. -/
inductive Obligation (V : Type*) where
  | own (v : V)
  | cross (u v : V)
  deriving DecidableEq

def Obligation.owner : Obligation V → V
  | .own v => v
  | .cross u _ => u

def Obligation.ok (rank : V → Part → ℕ) : Obligation V → Prop
  | .own v => rank v .input < rank v .output
  | .cross u v => rank u .output < rank v .input

instance (rank : V → Part → ℕ) (c : Obligation V) : Decidable (c.ok rank) := by
  cases c <;> simp only [Obligation.ok] <;> infer_instance

/-- Every rank assignment yields a vertex cover with at most one vertex per
violated request, regardless of whether ranks contain ties. -/
theorem cover_of_violations [DecidableEq V] (edges : Finset (V × V))
    (rows : Finset (Obligation V)) (rank : V → Part → ℕ)
    (present : ∀ e ∈ edges, Obligation.own e.1 ∈ rows ∧ Obligation.own e.2 ∈ rows ∧
      Obligation.cross e.1 e.2 ∈ rows ∧ Obligation.cross e.2 e.1 ∈ rows) :
    ∃ cover : Finset V, (∀ e ∈ edges, e.1 ∈ cover ∨ e.2 ∈ cover) ∧
      cover.card ≤ (rows.filter (fun c => ¬ c.ok rank)).card := by
  let bad := rows.filter (fun c => ¬ c.ok rank)
  refine ⟨bad.image Obligation.owner, ?_, Finset.card_image_le⟩
  intro e he
  obtain ⟨hu, hv, huv, hvu⟩ := present e he
  have member (c : Obligation V) (hc : c ∈ rows) (hn : ¬ c.ok rank) :
      c.owner ∈ bad.image Obligation.owner :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc, hn⟩)
  by_contra! no
  apply edge_requires_violation (rank e.1 .input) (rank e.1 .output)
    (rank e.2 .input) (rank e.2 .output)
  exact ⟨by_contra fun hn => no.1 (member _ hu hn), by_contra fun hn => no.2 (member _ hv hn),
    by_contra fun hn => no.1 (member _ huv hn), by_contra fun hn => no.2 (member _ hvu hn)⟩

/-- A unit vote. The two anchor labels are implicit. -/
structure Vote (V : Type*) where
  first : V
  second : V
  request : Request
  deriving DecidableEq

def score [LinearOrder β] (votes : List (Vote V)) (rank : V → β) : ℕ :=
  votes.countP fun v => decide (holds v.request (rank v.first) (rank v.second))

theorem append_score [LinearOrder β] (a b : List (Vote V)) (r : V → β) :
    score (a ++ b) r = score a r + score b r := by simp [score]

def addLabels (f : V → W) (v : Vote V) : Vote W := ⟨f v.first, f v.second, v.request⟩

theorem relabel_score [LinearOrder β] (vs : List (Vote V)) (f : V → W) (r : W → β) :
    score (vs.map (addLabels f)) r = score vs (r ∘ f) := by
  simp [score, addLabels, Function.comp_def]; rfl

/-- Two independently optimal weak orders on disjoint nonanchor labels fit one
global rank assignment, even with the same two anchors in all votes. -/
theorem independent_optima (a : List (Vote V)) (b : List (Vote W))
    (P Q : ℕ) (A : (∃ r : V → ℕ, score a r = P) ∧ ∀ r : V → ℕ, score a r ≤ P)
    (B : (∃ r : W → ℕ, score b r = Q) ∧ ∀ r : W → ℕ, score b r ≤ Q) :
    let votes := a.map (addLabels Sum.inl) ++ b.map (addLabels Sum.inr)
    (∃ r : V ⊕ W → ℕ, score votes r = P + Q) ∧
      ∀ r : V ⊕ W → ℕ, score votes r ≤ P + Q := by
  obtain ⟨⟨r, hr⟩, ha⟩ := A
  obtain ⟨⟨s, hs⟩, hb⟩ := B
  constructor
  · refine ⟨Sum.elim r s, ?_⟩
    simp [append_score, relabel_score, Function.comp_def, hr, hs]
  · intro z
    simp only [append_score, relabel_score]
    exact Nat.add_le_add (ha _) (hb _)

/-- The good block has one satisfiable vote. The bad block has h votes and optimum s.
Here e=q-p, d=ph-qs, and J=ed copies of the original instance. -/
theorem padding_margin (p q h s m k o : ℤ) :
    let e := q-p
    let d := p*h-q*s
    let J := e*d
    let good := d*p*m
    let bad := e*q*k
    q * (J*o + good + bad*s) - p * (J*m + good + bad*h) = J*q*(o-k) := by
  dsimp
  ring

theorem padding_iff (p q h s m k o : ℤ) (hq : 0 < q) (hpq : p < q)
    (deficit : q*s < p*h) :
    let e := q-p
    let d := p*h-q*s
    let J := e*d
    let good := d*p*m
    let bad := e*q*k
    p*(J*m+good+bad*h) ≤ q*(J*o+good+bad*s) ↔ k ≤ o := by
  dsimp
  have margin := padding_margin p q h s m k o
  dsimp at margin
  have hpos : 0 < (q-p)*(p*h-q*s)*q := by positivity
  constructor
  · intro h
    by_contra! hl
    have := mul_neg_of_pos_of_neg hpos (sub_neg.mpr hl)
    linarith
  · intro h
    have := mul_nonneg hpos.le (sub_nonneg.mpr h)
    linarith

end QuartetThreshold
