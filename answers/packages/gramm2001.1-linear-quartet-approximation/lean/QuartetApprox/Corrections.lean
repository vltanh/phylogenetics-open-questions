module
public import QuartetApprox.RootedBounds
@[expose] public section
namespace QuartetApprox

def finiteWords {α} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => alphabet.flatMap (fun x => (finiteWords alphabet k).map (x::·))

theorem mem_finiteWords {α} (alphabet : List α) (k : Nat) (word : List α) :
    word∈finiteWords alphabet k ↔ word.length=k ∧ ∀ x∈word, x∈alphabet := by
  induction k generalizing word with
  | zero =>
    simp [finiteWords,List.length_eq_zero_iff]
    rintro rfl
    simp
  | succ k ih =>
    cases word with
    | nil => simp [finiteWords]
    | cons x xs =>
      simp only [finiteWords,List.mem_flatMap,List.mem_map,List.cons.injEq,List.length_cons]
      constructor
      · rintro ⟨y,hy,ys,hys,heq⟩
        obtain ⟨hxy,hysx⟩ := heq
        subst y
        subst ys
        obtain ⟨hlen,hcover⟩ := (ih xs).mp hys
        exact ⟨by omega,fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hy) (hcover z)⟩
      · rintro ⟨hlen,hcover⟩
        exact ⟨x,hcover x (by simp),xs,(ih xs).mpr ⟨by omega,fun z hz => hcover z (List.mem_cons_of_mem x hz)⟩,rfl,rfl⟩

theorem finiteWords_length {α} (alphabet : List α) (k : Nat) :
    (finiteWords alphabet k).length=alphabet.length^k := by
  induction k with
  | zero => simp [finiteWords]
  | succ k ih => simp [finiteWords,List.length_flatMap,ih,pow_succ,Nat.mul_comm]

abbrev PlacementEdit := Nat × Finset Nat

def correctionEdits (extra : Finset Nat) (edges : List (Finset Nat)) (R : Nat) : List (List PlacementEdit) :=
  (List.range (R+1)).flatMap (fun r => finiteWords ((extra.sort (·≤·)).product edges) r)

theorem mem_correctionEdits (extra : Finset Nat) (edges : List (Finset Nat)) (R : Nat)
    (edits : List PlacementEdit) :
    edits∈correctionEdits extra edges R ↔ edits.length≤ R ∧ ∀ edit∈edits, edit.1∈extra ∧ edit.2∈edges := by
  have hproduct (edit : PlacementEdit) : edit∈(extra.sort (·≤·)).product edges ↔ edit.1∈extra ∧ edit.2∈edges := by
    rcases edit with ⟨x,e⟩
    simp
  simp only [correctionEdits,List.mem_flatMap,mem_finiteWords,List.mem_range,hproduct]
  constructor
  · rintro ⟨r,hr,hlen,hcover⟩
    exact ⟨by omega,hcover⟩
  · rintro ⟨hlen,hcover⟩
    exact ⟨edits.length,by omega,rfl,hcover⟩

def patchPlacement (base : Nat → Finset Nat) : List PlacementEdit → Nat → Finset Nat
  | [] => base
  | (x,e)::edits => Function.update (patchPlacement base edits) x e

theorem patch_target_map (base target : Nat → Finset Nat) (xs : List Nat) (x : Nat) :
    patchPlacement base (xs.map (fun y => (y,target y))) x=
      if x∈xs then target x else base x := by
  induction xs with
  | nil => simp [patchPlacement]
  | cons y ys ih =>
    by_cases h : x=y
    · subst x
      simp [patchPlacement]
    · simp [patchPlacement,ih,h]

/-- The source enumeration contains every correction of at most R erroneous
locations, using lists of edits of bounded length rather than all placements. -/
theorem correction_enumeration_complete (extra : Finset Nat) (edges : List (Finset Nat))
    (base target : Nat → Finset Nat) (R : Nat)
    (targets : ∀ x∈extra, target x∈edges)
    (budget : (extra.filter (fun x => base x≠target x)).card≤ R) :
    ∃ edits∈correctionEdits extra edges R, ∀ x∈extra, patchPlacement base edits x=target x := by
  let bad := extra.filter (fun x => base x≠target x)
  let edits := (bad.sort (·≤·)).map (fun x => (x,target x))
  refine ⟨edits,(mem_correctionEdits extra edges R edits).mpr ⟨?_,?_⟩,?_⟩
  · simpa [edits] using budget
  · intro edit hedit
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hedit
    have hxb : x∈bad := by simpa using hx
    have hxe := (Finset.mem_filter.mp hxb).1
    exact ⟨hxe,targets x hxe⟩
  · intro x hx
    rw [patch_target_map]
    by_cases hbad : x∈bad
    · simp [hbad]
    · have hgood : base x=target x := by
        by_contra h
        exact hbad (Finset.mem_filter.mpr ⟨hx,h⟩)
      simp [hbad,hgood]

theorem sum_map_bound (xs : List α) (f : α → Nat) (M : Nat)
    (bound : ∀ x∈xs, f x≤ M) : (xs.map f).sum≤ xs.length*M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have htail := ih (fun y hy => bound y (List.mem_cons_of_mem x hy))
    have hhead := bound x (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith

/-- For fixed repair budget R, the actual list enumeration has polynomial size. -/
theorem correctionEdits_length_bound (extra : Finset Nat) (edges : List (Finset Nat)) (R : Nat) :
    (correctionEdits extra edges R).length≤(R+1)*(extra.card*edges.length+1)^R := by
  let N := extra.card*edges.length
  have hprod : ((extra.sort (·≤·)).product edges).length=extra.card*edges.length := by
    simp [List.product,List.length_flatMap,Finset.length_sort]
  calc
    _ = ((List.range (R+1)).map (fun r => N^r)).sum := by
      simp only [correctionEdits,List.length_flatMap,finiteWords_length,hprod,N]
    _ ≤ (List.range (R+1)).length*(N+1)^R := by
      apply sum_map_bound
      intro r hr
      have hrR : r≤ R := by have := List.mem_range.mp hr; omega
      exact (Nat.pow_le_pow_left (show N≤ N+1 by omega) r).trans
        (Nat.pow_le_pow_right (by omega : 0< N+1) hrR)
    _ = _ := by simp [N]

/-- In the low-error regime, the real bounded-edit source enumeration
contains the comparator's true placements, with the original group bound. -/
theorem source_correction_witness (m b R : Nat) (hb : 2≤ b) (hm : 2*b≤ m)
    (t : Tree Nat) (valid : onLabels m t) (data : Profile) (C : ℚ)
    (density : (score 3 m data t : ℚ)≤ C*(m:ℚ)^2) (rounding : 12*(b:ℚ)^2*C≤ R) :
    ∃ A ⊆ Finset.range m, A.card=b ∧ ∃ B : Tree Nat,
      prune (fun x => decide (x∈A)) t=some B ∧
      (∀ e∈edgeNames B, (attachmentGroup A t e).card≤4*((m+b-1)/b)) ∧
      ∃ edits∈correctionEdits (Finset.range m\A) (edgeNames B) R,
        ∀ x∈Finset.range m\A,
          patchPlacement (predict data B) edits x=truePlace A x t := by
  obtain ⟨A,hsub,hcard,B,hp,hgroups,hbad⟩ := actual_good_backbone m b hb hm t valid data
  have hmpos : 0< m := by omega
  have budget := correction_budget m b (score 3 m data t)
    ((Finset.range m\A).filter (fun x => predict data B x≠truePlace A x t)).card R hmpos C density rounding hbad
  obtain ⟨edits,hedits,hexact⟩ := correction_enumeration_complete (Finset.range m\A) (edgeNames B)
    (predict data B) (fun x => truePlace A x t) R (fun x _ => truePlace_mem_edges A x t B hp) budget
  refine ⟨A,hsub,hcard,B,hp,?_,edits,hedits,hexact⟩
  intro e he
  simpa only [attachmentGroup,clade_onLabels m t valid] using hgroups e he

end QuartetApprox
