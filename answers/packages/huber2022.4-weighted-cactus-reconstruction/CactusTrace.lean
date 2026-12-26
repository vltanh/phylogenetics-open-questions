module
public import PathFactors

@[expose] public section
namespace WeightedSunlet.CactusTrace
open Factors

variable {P : ℕ → Type*}

/-- A transit between two branches at a cycle. None is its parent port. -/
structure Turn (P : ℕ → Type*) where
  node : ℕ
  enter : Option (P node)
  leave : Option (P node)

abbrev Marking (P : ℕ → Type*) := (n : ℕ) → Option (P n) → Option (P n) → ℝ

def profile (d : Marking P) (trace : List (Turn P)) : Multiset ℝ :=
  (trace.map (fun step => d step.node step.enter step.leave) : List ℝ)

theorem profile_agrees (d e : Marking P) (trace : List (Turn P)) (bound : ℕ)
    (past : ∀ t∈trace, t.node<bound) (known : ∀ i<bound, d i=e i) :
    profile d trace=profile e trace := by
  unfold profile
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [known t.node (past t ht)]

/-- Each parent row consists of the exterior multiset plus one port contrast.
Their common exterior and all those contrasts are uniquely identified. -/
theorem exterior_unique {I : Type*} (a b : I → ℝ) (A B : Multiset ℝ)
    (na : ∃ i j, a i ≠ a j) (nb : ∃ i j, b i ≠ b j)
    (rows : ∀ i, A+{a i}=B+{b i}) : A=B ∧ a=b := by
  classical
  obtain ⟨i,j,ha⟩ := na
  obtain ⟨k,l,hb⟩ := nb
  have ab : A≤B := (intersection_exterior b hb A).mp (fun t => by
    rw [←rows t]; exact Multiset.le_add_right _ _)
  have ba : B≤A := (intersection_exterior a ha B).mp (fun t => by
    rw [rows t]; exact Multiset.le_add_right _ _)
  have eq := le_antisymm ab ba
  subst B
  refine ⟨rfl,funext (fun t=>?_)⟩
  have h : ({a t} : Multiset ℝ)={b t} := add_left_cancel (rows t)
  simpa using h

/-- A finite rooted quotient in child-before-parent order. Arms specify the
actual lower-cycle transits between each chosen child representative and its port. -/
structure Layout (P : ℕ → Type*) (N : ℕ) where
  arm : (n : ℕ) → P n → List (Turn P)
  earlier : ∀ n<N, ∀ x, ∀ t∈arm n x, t.node<n

/-- Within- and outside-branch queries for a marking on a fixed layout.
The exterior on a node-to-root path does not depend on the child branch. -/
def localRow (L : Layout P N) (d : Marking P) (n : ℕ) (i j : P n) : Multiset ℝ :=
  (profile d (L.arm n i)+profile d (L.arm n j))+{d n (some i) (some j)}

def parentRow (L : Layout P N) (d : Marking P) (outside : ℕ → Multiset ℝ) (n : ℕ) (i : P n) :
    Multiset ℝ := profile d (L.arm n i)+(outside n+{d n (some i) none})

/-- Agreement of the measured factored profiles forces agreement of every
cycle port-to-port contrast in a finite network, irrespective of ties between
different cycles. The diagonal maps agree separately; they are not observed. -/
theorem agree {N : ℕ} (L : Layout P N) (d e : Marking P) (A B : ℕ → Multiset ℝ)
    (diag : ∀ n<N, ∀ x, d n x x=e n x x)
    (symD : ∀ n<N, ∀ x y, d n x y=d n y x) (symE : ∀ n<N, ∀ x y, e n x y=e n y x)
    (nonD : ∀ n<N, ∃ i j, d n (some i) none≠d n (some j) none)
    (nonE : ∀ n<N, ∃ i j, e n (some i) none≠e n (some j) none)
    (near : ∀ n<N, ∀ i j, i≠j → localRow L d n i j = localRow L e n i j)
    (far : ∀ n<N, ∀ i, parentRow L d A n i = parentRow L e B n i) :
    ∀ n<N, d n=e n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have arms (i : P n) : profile d (L.arm n i) = profile e (L.arm n i) :=
      profile_agrees _ _ _ n (L.earlier n hn i) (fun k hk => ih k hk (hk.trans hn))
    have cross (i : P n) : A n+{d n (some i) none}=B n+{e n (some i) none} := by
      have h := far n hn i; unfold parentRow at h
      rw [arms] at h;exact add_left_cancel h
    obtain ⟨_,parent⟩ := exterior_unique _ _ (A n) (B n) (nonD n hn) (nonE n hn) cross
    funext x y
    cases x with
    | none =>
      cases y with
      | none => exact diag n hn none
      | some y =>
        rw [symD n hn none (some y),symE n hn none (some y)]
        exact congrFun parent y
    | some x =>
      cases y with
      | none => exact congrFun parent x
      | some y =>
        by_cases eq : x=y
        · subst y;exact diag n hn _
        have h := near n hn x y eq
        unfold localRow at h
        rw [arms x,arms y] at h
        have singles := add_left_cancel h
        simpa using singles

end WeightedSunlet.CactusTrace
