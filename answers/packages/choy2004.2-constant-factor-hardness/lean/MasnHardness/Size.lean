module

public import MasnHardness.Assignments
public import MasnHardness.Schedule
public import MasnHardness.Product

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {M : Finset (Triple q)} {I J : Instance}

lemma forked_number {V α β : Type} [DecidableEq V] {N : Network V α}
    {g : α → β} {hg : Function.Injective g} (h : forked N) : forked (number N g hg) :=
  (code_out N.root_mem).trans h

lemma base_root (h : DegreeThree M) (t : ℕ) :
    forked (canonical (base h t) (base_sound h t)) := by
  have b := base_sound h t
  have s : ∀ {x : Form (Token q t)} (g : x.sound), (∃ l r, x = .fork l r) →
      forked (canonical x g) := by
    rintro x g ⟨l,r,rfl⟩
    exact form_two g (Form.contains_self _)
  exact s b (base_fork h t)

lemma routing_good (hq : 0 < q) (h : DegreeThree M) (t : ℕ) : Good (routing hq h t) := by
  unfold Good IsInstance routing
  refine ⟨⟨number_tree (hg:=ticket_inj q t) (canonical_tree _),number_reduced (hg:=ticket_inj q t) (canonical_reduced _),
    number_reduced (hg:=ticket_inj q t) (board_reduced hq t),?_⟩,forked_number (hg:=ticket_inj q t) (base_root h t),
    forked_number (hg:=ticket_inj q t) (board_root hq t)⟩
  simp [number_labels,canonical_labels,base_tags,board_labels]

lemma routing_score (hq : 0 < q) (h : DegreeThree M) (t : ℕ)
    (g : 11*(q+1) ≤ t+2+2*(q+1)) :
    points (routing hq h t) = t+2+2*(q+1)+MatchingOpt M := by
  let _ : Nonempty (Token q t) := ⟨.cap⟩
  unfold points routing
  exact (number_opt (ticket_inj q t) _ (Function.leftInverse_invFun (ticket_inj q t))).trans
    (Proof.board_score hq h t g)

lemma routing_cost (hq : 0 < q) (h : DegreeThree M) (t : ℕ) :
    cost (routing hq h t) = 6*(q+1)^2+44*(q+1)+4*t+6 := by
  have k := form_size (base_sound h t)
  rw [base_tags,card_univ,token_size] at k
  simp only [cost,routing,number_size]
  change (base h t).nodes.card + (univ : Finset (Point q t)).card = _
  rw [card_univ,point_size]
  omega

lemma triple_count (h : DegreeThree M) : M.card ≤ 3*q := by
  have m : Set.MapsTo Prod.fst (M : Set (Triple q)) (univ : Finset (Fin q)) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise m]
  exact (sum_le_card_nsmul _ _ 3 (fun v _ => (h v).1)).trans (by simp [Nat.mul_comm])

lemma pair_bound (M : Finset (Triple q)) : (PairFamily M).card ≤ 2*q + 2*M.card := by
  let a := (range q).image fun i => (i,q+i)
  let b := (range q).image fun i => (q+i,i)
  let c := M.image fun e => (e.1.val,e.2.2.val)
  let d := M.image fun e => (q+e.2.2.val,q+e.1.val)
  have ha : a.card ≤ q := card_image_le.trans (card_range _).le
  have hb : b.card ≤ q := card_image_le.trans (card_range _).le
  have hc : c.card ≤ M.card := card_image_le
  have hd : d.card ≤ M.card := card_image_le
  have u := card_union_le a b
  have v := card_union_le (a ∪ b) c
  have w := card_union_le (a ∪ b ∪ c) d
  change (a ∪ b ∪ c ∪ d).card ≤ _
  omega

lemma offset_size (hq : 0 < q) (h : DegreeThree M) :
    11*(q+1) ≤ Offset M ∧ Offset M ≤ 31*q := by
  have le : 2*q ≤ (PairFamily M).card := by
    let a := fun i => (i,q+i)
    let b := fun i => (q+i,i)
    have sub : (range q).image a ∪ (range q).image b ⊆ PairFamily M :=
      subset_union_left.trans subset_union_left
    have ia : Function.Injective a := fun _ _ e => (Prod.mk.inj e).1
    have ib : Function.Injective b := fun _ _ e => (Prod.mk.inj e).2
    have d : Disjoint ((range q).image a) ((range q).image b) := by
      apply disjoint_left.mpr
      intro x f g
      obtain ⟨i,m,rfl⟩ := mem_image.mp f
      obtain ⟨j,_,e⟩ := mem_image.mp g
      have := (show q+j = i from (Prod.mk.inj e).1)
      rw [mem_range] at m
      omega
    have s := card_le_card sub
    rwa [card_union_of_disjoint d,card_image_of_injective _ ia,card_image_of_injective _ ib,
      card_range,← two_mul] at s
  have l := pair_bound M
  have b := triple_count h
  unfold Offset
  omega

lemma quadratic_cost (hq : 0 < q) (h : DegreeThree M) (b : t ≤ 31*q) :
    cost (routing hq h t) + 1 ≤ 200*(q+1)^2 := by
  rw [routing_cost]
  nlinarith

/-- `thm:specified` The specified construction has a quadratic vertex bound and the prescribed offset. -/
theorem Proof.specified {q : ℕ} {M : Finset (Triple q)} (hq : 0 < q) (h : DegreeThree M) :
    let I := offsetBuild q M
    Good I ∧ cost I + 1 ≤ 200*(q+1)^2 ∧
      points I = Offset M + MatchingOpt M ∧ Offset M ≤ 31*q := by
  rw [offsetBuild,dite_eq_left (And.intro hq h)]
  have ⟨lo,hi⟩ := offset_size hq h
  have a : guardLength M + 2 + 2*(q+1) = Offset M := by unfold guardLength; omega
  exact ⟨routing_good hq h _,quadratic_cost hq h (by omega),
    (routing_score hq h _ (by rw [a];exact lo)).trans (congrArg (· + MatchingOpt M) a),hi⟩

/-- `cor:offset` A cubic bound follows for the offset challenge. -/
theorem Proof.exact_offset_reduction :
    ∃ c : ℕ, ∃ build : (q : ℕ) → Finset (Triple q) → Instance,
      ∀ (q : ℕ) (M : Finset (Triple q)), 0 < q → DegreeThree M →
        let I := build q M
        IsInstance I ∧ I.1.vertices.card + I.2.vertices.card ≤ c * (q + 1)^3 ∧
          AgreementOpt I.1 I.2 = Offset M + MatchingOpt M ∧ Offset M ≤ 31 * q := by
  refine ⟨200,offsetBuild,?_⟩
  intro q M hq h
  obtain ⟨u,b,v,k⟩ := Proof.specified hq h
  have p : (q+1)^2 ≤ (q+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨u.1,(Nat.le_succ _).trans (b.trans (Nat.mul_le_mul_left _ p)),v,k⟩

/-- `thm:compact` The shorter guard gives an offset independent of the number of triples. -/
theorem Proof.short_guard {q : ℕ} {M : Finset (Triple q)} (hq : 0 < q) (h : DegreeThree M) :
    let I := compactBuild q M
    Good I ∧ cost I + 2 = 6*(q+1)^2+80*(q+1) ∧
      points I = 11*(q+1) + MatchingOpt M := by
  rw [compactBuild,dite_eq_left (And.intro hq h)]
  refine ⟨routing_good hq h _,?_,?_⟩
  · rw [routing_cost]
    omega
  · rw [routing_score _ _ _ (by omega)]
    omega

end
end MasnHardnessChallenge
