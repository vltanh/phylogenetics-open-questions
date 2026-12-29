module

public import MinimumDecisive
public import Mathlib.Data.Finset.Sort

/-! Checked branching certificates for explicit four-way partition systems. -/
@[expose] public section
namespace MinimumDecisive.Certificate
open Finset

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq, Repr

def Quad.edge (q : Quad) : Finset Nat := {q.a,q.b,q.c,q.d}

def family (Q : Array Quad) : Finset (Finset Nat) := Q.toList.toFinset.image Quad.edge

abbrev State := Nat → Option (Fin 4)

def put (s : State) (v : Nat) (c : Fin 4) : State :=
  fun x => if x=v then some c else s x

def hit (s : State) (q : Quad) : Bool :=
  decide (∀ c : Fin 4, s q.a = some c ∨ s q.b = some c ∨ s q.c = some c ∨ s q.d = some c)

/-- A leaf names an observed quartet. A branch stores its vertex followed by
    three two-byte offsets into the four child subtrees. The offsets keep evaluation linear. -/
def replay (Q : Array Quad) : Nat → Nat → State → Bool
  | 0, _, _ => false
  | fuel+1, code, s =>
    let tag := code % 256
    if tag < 200 then (Q[tag]?).any (hit s)
    else
      let v := tag-200
      let body := code >>> 56
      replay Q fuel body (put s v 0) &&
      replay Q fuel (body >>> (8*((code >>> 8)%65536))) (put s v 1) &&
      replay Q fuel (body >>> (8*((code >>> 24)%65536))) (put s v 2) &&
      replay Q fuel (body >>> (8*((code >>> 40)%65536))) (put s v 3)

private theorem replay_sound {Q : Array Quad} (fuel code : Nat) (s : State)
    (checked : replay Q fuel code s = true) (f : Nat → Fin 4)
    (agrees : ∀ x c, s x = some c → f x = c) : ∃ e ∈ family Q, Rainbow f e := by
  induction fuel generalizing code s with
  | zero => simp [replay] at checked
  | succ fuel ih =>
    simp only [replay] at checked
    split at checked
    case isTrue low =>
      cases hq : Q[code%256]? with
      | none => simp [hq] at checked
      | some q =>
        simp [hq, hit] at checked
        have hmem : q ∈ Q := Array.getElem?_eq_some_iff.mp hq |>.elim (fun h eq => eq ▸ Array.getElem_mem h)
        refine ⟨q.edge,mem_image_of_mem _ (by simpa using hmem),?_⟩
        intro i
        simp only [Quad.edge,exists_mem_insert,mem_singleton,exists_eq_left]
        rcases checked i with h | h | h | h
        · exact Or.inl (agrees _ _ h)
        · exact Or.inr (Or.inl (agrees _ _ h))
        · exact Or.inr (Or.inr (Or.inl (agrees _ _ h)))
        · exact Or.inr (Or.inr (Or.inr (agrees _ _ h)))
    case isFalse high =>
      simp only [Bool.and_eq_true] at checked
      let v := code%256-200
      have update (c : Fin 4) (eq : f v=c) : ∀ x j, put s v c x = some j → f x = j := by
        intro x j mem
        by_cases same : x=v
        · subst x; simpa [put, ← eq] using mem
        · exact agrees x j (by simpa [put,same] using mem)
      generalize h : f v = j
      fin_cases j
      · exact ih _ _ checked.1.1.1 (update 0 h)
      · exact ih _ _ checked.1.1.2 (update 1 h)
      · exact ih _ _ checked.1.2 (update 2 h)
      · exact ih _ _ checked.2 (update 3 h)

def initial (q : Quad) : State :=
  put (put (put (put (fun _ => none) q.a 0) q.b 1) q.c 2) q.d 3

def approves (Q : Array Quad) (row : Quad × Nat) := replay Q 16 row.2 (initial row.1)

/-- A certificate forces a rainbow edge whenever its four anchor taxa have distinct colors.
    The anchor's colors may occur in any order. -/
theorem approves_sound {Q : Array Quad} {row : Quad × Nat} (ok : approves Q row = true)
    {f : Nat → Fin 4} (anchor : Rainbow f row.1.edge) : ∃ e ∈ family Q, Rainbow f e := by
  let q := row.1
  let g : Fin 4 → Fin 4 := ![f q.a,f q.b,f q.c,f q.d]
  have onto : Function.Surjective g := by
    intro j
    have h := anchor j
    simp only [Quad.edge,exists_mem_insert,mem_singleton,exists_eq_left] at h
    rcases h with h | h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  let e := Equiv.ofBijective g (Finite.surjective_iff_bijective.mp onto)
  let f' (x : Nat) := e.symm (f x)
  have agree (x : Nat) (c : Fin 4) (seen : initial q x = some c) : f' x = c := by
    simp only [initial,put] at seen
    split at seen <;> rename_i h
    · subst x; have eq : c = 3 := by simpa using seen.symm
      subst c; exact e.symm_apply_apply 3
    split at seen <;> rename_i h
    · subst x; have eq : c = 2 := by simpa using seen.symm
      subst c; exact e.symm_apply_apply 2
    split at seen <;> rename_i h
    · subst x; have eq : c = 1 := by simpa using seen.symm
      subst c; exact e.symm_apply_apply 1
    split at seen <;> rename_i h
    · subst x; have eq : c = 0 := by simpa using seen.symm
      subst c; exact e.symm_apply_apply 0
    · contradiction
  obtain ⟨F,mem,colors⟩ := replay_sound 16 row.2 (initial q) ok f' agree
  refine ⟨F,mem,fun i => ?_⟩
  obtain ⟨x,hx,col⟩ := colors (e.symm i)
  exact ⟨x,hx,e.symm.injective col⟩

theorem tight_of_certificates {n : Nat} (Q : Array Quad) (rows : List (Quad × Nat))
    (covers : (range n).powersetCard 4 ⊆ (rows.map (fun r => r.1.edge)).toFinset)
    (checks : rows.all (approves Q) = true) : Tight 4 (range n) (family Q) := by
  classical
  intro f uses
  choose pick inside col using uses
  let picked := (univ : Finset (Fin 4)).image pick
  have inj : Function.Injective pick := fun i j eq => (col i).symm.trans ((congrArg f eq).trans (col j))
  have member : picked ∈ (range n).powersetCard 4 := by
    apply mem_powersetCard.mpr
    exact ⟨by intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact inside i,
      by simp [picked,card_image_of_injective _ inj]⟩
  obtain ⟨row,hr,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (covers member))
  apply approves_sound (List.all_eq_true.mp checks _ hr)
  rw [eq]
  intro i
  exact ⟨pick i,mem_image_of_mem _ (mem_univ i),col i⟩

def anchors (n : Nat) : List Quad :=
  (List.range n).flatMap fun d =>
  (List.range d).flatMap fun c =>
  (List.range c).flatMap fun b =>
  (List.range b).map fun a => ⟨a,b,c,d⟩
theorem covers_of_order (n : Nat) (rows : List (Quad × Nat)) (order : rows.map Prod.fst = anchors n) :
    (range n).powersetCard 4 ⊆ (rows.map (fun r => r.1.edge)).toFinset := by
  intro F hF
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hF
  obtain ⟨a,b,c,d,sorted⟩ := List.length_eq_four.mp (show F.sort.length=4 by simpa using sz)
  have ascending := F.sortedLT_sort.pairwise
  rw [sorted] at ascending
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, List.Pairwise.nil, and_true, false_implies, forall_const] at ascending
  have eq := F.sort_toFinset (· ≤ ·)
  rw [sorted] at eq
  simp only [List.toFinset_cons,List.toFinset_nil] at eq
  have dn : d<n := mem_range.mp (sub (by rw [←eq]; simp))
  have mem : (⟨a,b,c,d⟩ : Quad) ∈ anchors n := by
    simp only [anchors,List.mem_flatMap,List.mem_range,List.mem_map]
    exact ⟨d,dn,c,by omega,b,by omega,a,by omega,rfl⟩
  rw [←order] at mem
  obtain ⟨r,hr,h⟩ := List.mem_map.mp mem
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,by rw [h]; exact eq⟩)

theorem uniform_of_check (n : Nat) (Q : Array Quad)
    (ok : Q.toList.all (fun q => decide (q.edge.card=4 ∧ ∀ x ∈ q.edge, x < n)) = true) :
    family Q ⊆ (range n).powersetCard 4 := by
  intro F mem
  obtain ⟨q,hq,rfl⟩ := mem_image.mp mem
  have test := List.all_eq_true.mp ok q (List.mem_toFinset.mp hq)
  simp only [decide_eq_true_eq] at test
  exact mem_powersetCard.mpr ⟨fun x hx => mem_range.mpr (test.2 x hx),test.1⟩

end MinimumDecisive.Certificate
