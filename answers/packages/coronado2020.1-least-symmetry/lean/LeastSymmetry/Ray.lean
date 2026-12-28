import LeastSymmetry.Pairing

namespace LeastSymmetry

/-- Actual unordered root-decomposition shapes on 3*2^k leaves. The published
optimal-split criterion gives exactly these alternatives: the unique pair of
perfect trees of sizes 2^k and 2^(k+1), or an unordered pair from the previous
size. At k=0 there is the unique three-leaf rooted binary shape. -/
def RayShape : ℕ → Type
  | 0 => Unit
  | k+1 => Unit ⊕ Sym2 (RayShape k)

instance rayDecidableEq (k : ℕ) : DecidableEq (RayShape k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Unit ⊕ Sym2 (RayShape k)))

instance rayFintype (k : ℕ) : Fintype (RayShape k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Unit ⊕ Sym2 (RayShape k)))

/-- Symmetry vertices, not a free rank assignment. The exceptional split has
(2^(k+1)-1)+(2^(k+2)-1) symmetric vertices and a nonsymmetric root. -/
def raySymmetry : (k : ℕ) → RayShape k → ℕ
  | 0, _ => 1
  | k+1, .inl _ => 3*2^(k+1)-2
  | k+1, .inr q => pairScore (raySymmetry k) q

/-- The three minimum 48-leaf shapes are specified literally. -/
def baseA : RayShape 4 := by
  let e : RayShape 0 := ()
  let a : RayShape 1 := .inr s(e,e)
  let b : RayShape 1 := .inl ()
  let p : RayShape 2 := .inr s(a,a)
  let q : RayShape 2 := .inr s(a,b)
  let u : RayShape 3 := .inr s(p,q)
  exact .inr s(u,u)

def baseB : RayShape 4 := by
  let e : RayShape 0 := ()
  let a : RayShape 1 := .inr s(e,e)
  let b : RayShape 1 := .inl ()
  let p : RayShape 2 := .inr s(a,a)
  let q : RayShape 2 := .inr s(a,b)
  let u : RayShape 3 := .inr s(p,q)
  let v : RayShape 3 := .inr s(p,p)
  exact .inr s(u,v)

def baseC : RayShape 4 := by
  let e : RayShape 0 := ()
  let a : RayShape 1 := .inr s(e,e)
  let b : RayShape 1 := .inl ()
  let p : RayShape 2 := .inr s(a,a)
  let q : RayShape 2 := .inr s(a,b)
  let u : RayShape 3 := .inr s(p,q)
  let w : RayShape 3 := .inr s(q,q)
  exact .inr s(u,w)

-- Evaluate the finite base certificate on ordered presentations of the
-- unordered shape type. In particular, the computation never reduces a quotient.
private def RayPresentation : ℕ → Type
  | 0 => Unit
  | k + 1 => Unit ⊕ (RayPresentation k × RayPresentation k)

private def toRayShape : (k : ℕ) → RayPresentation k → RayShape k
  | 0, u => u
  | _ + 1, .inl u => .inl u
  | k + 1, .inr (a, b) => .inr s(toRayShape k a, toRayShape k b)

private def samePresentation : (k : ℕ) → RayPresentation k → RayPresentation k → Bool
  | 0, _, _ => true
  | _ + 1, .inl _, .inl _ => true
  | k + 1, .inr (a, b), .inr (c, d) =>
    (samePresentation k a c && samePresentation k b d) ||
      (samePresentation k a d && samePresentation k b c)
  | _ + 1, _, _ => false

private theorem samePresentation_iff (k : ℕ) (x y : RayPresentation k) :
    samePresentation k x y = true ↔ toRayShape k x = toRayShape k y := by
  induction k with
  | zero => cases x; cases y; constructor <;> intro _ <;> rfl
  | succ k ih =>
    rcases x with u | ⟨a, b⟩ <;> rcases y with v | ⟨c, d⟩
    · cases u; cases v; constructor <;> intro _ <;> rfl
    · change false = true ↔ (Sum.inl u : Unit ⊕ Sym2 (RayShape k)) = Sum.inr _
      simp
    · change false = true ↔ (Sum.inr _ : Unit ⊕ Sym2 (RayShape k)) = Sum.inl v
      simp
    · change ((samePresentation k a c && samePresentation k b d) ||
          (samePresentation k a d && samePresentation k b c)) = true ↔
        (Sum.inr s(toRayShape k a, toRayShape k b) : Unit ⊕ Sym2 (RayShape k)) =
          Sum.inr s(toRayShape k c, toRayShape k d)
      simp only [Bool.or_eq_true, Bool.and_eq_true, ih, Sum.inr.injEq, Sym2.eq_iff]

private def presentationSymmetry : (k : ℕ) → RayPresentation k → ℕ
  | 0, _ => 1
  | k + 1, .inl _ => 3*2^(k+1)-2
  | k + 1, .inr (a, b) =>
    presentationSymmetry k a + presentationSymmetry k b + if samePresentation k a b then 1 else 0

private theorem presentationSymmetry_eq (k : ℕ) (x : RayPresentation k) :
    presentationSymmetry k x = raySymmetry k (toRayShape k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases x with u | ⟨a, b⟩
    · rfl
    · change presentationSymmetry k a + presentationSymmetry k b +
          (if samePresentation k a b = true then 1 else 0) =
        pairScore (raySymmetry k) s(toRayShape k a, toRayShape k b)
      rw [pairScore_mk, ih a, ih b]
      have heq := samePresentation_iff k a b
      by_cases h : toRayShape k a = toRayShape k b
      · rw [if_pos h, if_pos (heq.mpr h)]
      · rw [if_neg h, if_neg (fun hcode => h (heq.mp hcode))]

private def presentations : (k : ℕ) → List (RayPresentation k)
  | 0 => [()]
  | k + 1 => Sum.inl () :: (presentations k).flatMap (fun a =>
      (presentations k).map (fun b => Sum.inr (a, b)))

private theorem presentation_exists (k : ℕ) (t : RayShape k) :
    ∃ x ∈ presentations k, toRayShape k x = t := by
  induction k with
  | zero => cases t; exact ⟨(), List.mem_cons_self, rfl⟩
  | succ k ih =>
    rcases t with u | q
    · cases u; exact ⟨Sum.inl (), List.mem_cons_self, rfl⟩
    · induction q using Sym2.ind with | _ a b =>
      obtain ⟨x, hx, hxa⟩ := ih a
      obtain ⟨y, hy, hyb⟩ := ih b
      refine ⟨Sum.inr (x, y), List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩), ?_⟩
      change Sum.inr s(toRayShape k x, toRayShape k y) = Sum.inr s(a,b)
      rw [hxa, hyb]

private def basePresentations : RayPresentation 4 × RayPresentation 4 × RayPresentation 4 := by
  let a : RayPresentation 1 := .inr ((), ())
  let b : RayPresentation 1 := .inl ()
  let p : RayPresentation 2 := .inr (a, a)
  let q : RayPresentation 2 := .inr (a, b)
  let u : RayPresentation 3 := .inr (p, q)
  let v : RayPresentation 3 := .inr (p, p)
  let w : RayPresentation 3 := .inr (q, q)
  exact (.inr (u, u), .inr (u, v), .inr (u, w))

/-- Base case is a finite exact statement about all 67 unordered root shapes. -/
theorem base_minimum : ∀ t : RayShape 4,
    29 ≤ raySymmetry 4 t ∧
    (raySymmetry 4 t=29 ↔ t=baseA ∨ t=baseB ∨ t=baseC) := by
  intro t
  obtain ⟨x, hx, rfl⟩ := presentation_exists 4 t
  have checked : (presentations 4).all (fun y => decide
    (29 ≤ presentationSymmetry 4 y ∧
      (presentationSymmetry 4 y = 29 ↔
        samePresentation 4 y basePresentations.1 = true ∨
        samePresentation 4 y basePresentations.2.1 = true ∨
        samePresentation 4 y basePresentations.2.2 = true))) = true := by
    decide
  have h := of_decide_eq_true (List.all_eq_true.mp checked x hx)
  simpa only [presentationSymmetry_eq, samePresentation_iff,
    show toRayShape 4 basePresentations.1 = baseA from rfl,
    show toRayShape 4 basePresentations.2.1 = baseB from rfl,
    show toRayShape 4 basePresentations.2.2 = baseC from rfl] using h

theorem base_distinct : baseA≠baseB ∧ baseA≠baseC ∧ baseB≠baseC := by
  decide

/-- At every doubling take the three unordered pairs of distinct optimizers. -/
def rayTriple : (r : ℕ) → Fin 3 → RayShape (r+4)
  | 0, i => if i=0 then baseA else if i=1 then baseB else baseC
  | r+1, i =>
    if i=0 then .inr s(rayTriple r 0,rayTriple r 1)
    else if i=1 then .inr s(rayTriple r 0,rayTriple r 2)
    else .inr s(rayTriple r 1,rayTriple r 2)

@[simp] theorem rayTriple_zero (r : ℕ) :
    rayTriple (r+1) 0 = .inr s(rayTriple r 0,rayTriple r 1) := by
  simp [rayTriple]
  rfl
@[simp] theorem rayTriple_one (r : ℕ) :
    rayTriple (r+1) 1 = .inr s(rayTriple r 0,rayTriple r 2) := by
  simp [rayTriple]
  rfl
@[simp] theorem rayTriple_two (r : ℕ) :
    rayTriple (r+1) 2 = .inr s(rayTriple r 1,rayTriple r 2) := by
  simp [rayTriple]
  rfl

theorem rayTriple_distinct (r : ℕ) :
    rayTriple r 0≠rayTriple r 1 ∧ rayTriple r 0≠rayTriple r 2 ∧
    rayTriple r 1≠rayTriple r 2 := by
  induction r with
  | zero => simpa [rayTriple] using base_distinct
  | succ r ih =>
    have h := three_pairs_distinct (rayTriple r 0) (rayTriple r 1)
      (rayTriple r 2) ih.1 ih.2.1 ih.2.2
    rw [rayTriple_zero, rayTriple_one, rayTriple_two]
    exact ⟨fun he => h.1 (Sum.inr.inj he), fun he => h.2.1 (Sum.inr.inj he),
      fun he => h.2.2 (Sum.inr.inj he)⟩

/-- The exceptional root split is strictly above the optimal equal split. -/
theorem exceptional_above (r : ℕ) :
    29*2^(r+1) < 3*2^(r+5)-2 := by
  have hp : 0 < 2^r := pow_pos (by decide : 0<2) r
  rw [pow_succ (2 : ℕ) r, pow_add (2 : ℕ) r 5]
  norm_num
  omega

/-- Closed all-size ray minimum and complete classification of every
attaining unordered tree shape. -/
theorem ray_minimum (r : ℕ) : ∀ t : RayShape (r+4),
    29*2^r ≤ raySymmetry (r+4) t ∧
    (raySymmetry (r+4) t = 29*2^r ↔
      t=rayTriple r 0 ∨ t=rayTriple r 1 ∨ t=rayTriple r 2) := by
  induction r with
  | zero => simpa [rayTriple] using base_minimum
  | succ r ih =>
    intro t
    have hlo : ∀ x : RayShape (r+4), 29*2^r ≤ raySymmetry (r+4) x := fun x => (ih x).1
    have heq : ∀ x : RayShape (r+4), raySymmetry (r+4) x=29*2^r ↔
        x=rayTriple r 0 ∨ x=rayTriple r 1 ∨ x=rayTriple r 2 := fun x => (ih x).2
    have hd := rayTriple_distinct r
    rcases t with u | q
    · have hlarge := exceptional_above r
      refine ⟨Nat.le_of_lt hlarge, ?_⟩
      rw [rayTriple_zero, rayTriple_one, rayTriple_two]
      constructor
      · intro he
        exact False.elim ((Nat.ne_of_gt hlarge) he)
      · rintro (he | he | he) <;> cases he
    · have hbound : 2*(29*2^r) ≤ pairScore (raySymmetry (r+4)) q := by
        induction q using Sym2.ind with | _ x y =>
          have hx := hlo x
          have hy := hlo y
          simp only [pairScore_mk]
          split_ifs <;> omega
      have he := three_pairs_exhaust (raySymmetry (r+4)) (29*2^r)
        (rayTriple r 0) (rayTriple r 1) (rayTriple r 2)
        hd.1 hd.2.1 hd.2.2 hlo heq q
      have hn : 29*2^(r+1)=2*(29*2^r) := by rw [pow_succ]; ring
      refine ⟨by simpa only [raySymmetry, hn] using hbound, ?_⟩
      rw [rayTriple_zero, rayTriple_one, rayTriple_two]
      change pairScore (raySymmetry (r+4)) q = 29*2^(r+1) ↔
        (Sum.inr q : Unit ⊕ Sym2 (RayShape (r+4))) = Sum.inr s(rayTriple r 0, rayTriple r 1) ∨
          Sum.inr q = Sum.inr s(rayTriple r 0, rayTriple r 2) ∨
          Sum.inr q = Sum.inr s(rayTriple r 1, rayTriple r 2)
      simpa only [hn, Sum.inr.injEq] using he

/-- The three explicit representatives are pairwise different unordered
shapes, and every optimizer is one of them. -/
def minimumRayEquiv (r : ℕ) :
    {t : RayShape (r+4) // raySymmetry (r+4) t=29*2^r} ≃ Fin 3 where
  toFun t := if t.val=rayTriple r 0 then 0 else if t.val=rayTriple r 1 then 1 else 2
  invFun i := ⟨rayTriple r i, by
    have hx := (ray_minimum r (rayTriple r i)).2
    apply hx.mpr
    fin_cases i <;> simp⟩
  left_inv t := by
    apply Subtype.ext
    have hx := (ray_minimum r t.val).2.mp t.property
    rcases hx with h | h | h
    · simp [h]
    · have hd := rayTriple_distinct r
      simp [h,Ne.symm hd.1]
    · have hd := rayTriple_distinct r
      simp [h,Ne.symm hd.2.1,Ne.symm hd.2.2]
  right_inv i := by
    have hd := rayTriple_distinct r
    fin_cases i <;> simp [hd.1,hd.2.1,hd.2.2,Ne.symm hd.1,
      Ne.symm hd.2.1,Ne.symm hd.2.2]

/-- Exactly three minimizing shapes for every n=48*2^r. -/
theorem ray_minimum_count (r : ℕ) :
    Nat.card {t : RayShape (r+4) // raySymmetry (r+4) t=29*2^r}=3 := by
  rw [Nat.card_congr (minimumRayEquiv r)]
  simp

/-- The actual maximally balanced shape on the same ray: double the
previous tree at every root. -/
def balancedRay : (k : ℕ) → RayShape k
  | 0 => ()
  | k+1 => .inr s(balancedRay k, balancedRay k)

/-- Its symmetry count is derived from the tree constructor, not supplied
as an arithmetic hypothesis. -/
theorem balancedRay_symmetry (k : ℕ) :
    raySymmetry k (balancedRay k) = 2^(k+1)-1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 0<2^(k+1) := pow_pos (by decide : 0<2) (k+1)
    change pairScore (raySymmetry k) s(balancedRay k, balancedRay k) = 2^(k+1+1)-1
    rw [pairScore_mk, if_pos rfl, ih, pow_succ (2 : ℕ) (k+1)]
    omega

/-- At n=48*2^r the maximally balanced tree has 32*2^r-1 symmetries. -/
theorem balancedRay_at_48 (r : ℕ) :
    raySymmetry (r+4) (balancedRay (r+4))=32*2^r-1 := by
  rw [balancedRay_symmetry,show r+4+1=r+5 by omega,pow_add]
  norm_num
  omega

/-- The maximal-balanced symmetry count exceeds the minimum by a linear
amount, so the corresponding automorphism orders have an exponential ratio. -/
theorem ray_gap (r : ℕ) :
    (32*2^r-1) - 29*2^r = 3*2^r-1 := by
  have hp : 0<2^r := pow_pos (by decide : 0<2) r
  omega

end LeastSymmetry
