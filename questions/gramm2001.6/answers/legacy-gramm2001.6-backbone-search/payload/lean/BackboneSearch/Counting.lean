module
public import BackboneSearch.Projection

@[expose] public section
namespace BackboneSearch

theorem sum_indicator {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (es : List α) (a : α) (v : Nat) :
    (es.map (fun e => if e = a then v else 0)).sum = es.count a * v := by
  induction es with
  | nil => simp
  | cons e es ih =>
    by_cases h : e = a
    · subst e
      simp [ih, Nat.add_mul, Nat.add_comm]
    · simp [h, Ne.symm h, ih, Nat.add_mul]

theorem sum_fibres {α β : Type} [BEq β] [LawfulBEq β] [DecidableEq β] (ps : List α) (es : List β)
    (nd : es.Nodup) (f : α → β) (inside : ∀ p ∈ ps, f p ∈ es) (F : β → Nat) :
    (ps.map (fun p => F (f p))).sum = (es.map (fun e => (ps.map f).count e * F e)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hfp := inside p (by simp)
    have ht : ∀ p ∈ ps, f p ∈ es := fun p hp => inside p (by simp [hp])
    have hc := List.count_eq_one_of_mem nd hfp
    have split (e : β) : ((f p :: ps.map f).count e) * F e =
        (if e = f p then F e else 0) + (ps.map f).count e * F e := by
      by_cases h : e = f p
      · subst e
        simp [Nat.add_mul, Nat.add_comm]
      · simp [List.count_cons, h, Ne.symm h]
    simp only [List.map_cons, List.sum_cons]
    simp_rw [split]
    rw [List.sum_map_add]
    have one : (es.map (fun e => if e = f p then F e else 0)).sum = F (f p) := by
      have eq : (fun e => if e = f p then F e else 0) =
          (fun e => if e = f p then F (f p) else 0) := by
        funext e
        split <;> simp_all
      rw [eq, sum_indicator, hc, Nat.one_mul]
    rw [one, ih ht]

theorem sum_map_mul (l : List α) (a : Nat) (f : α → Nat) :
    (l.map (fun x => a * f x)).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem sum_filter_map (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h, ih]

theorem sum_flatMap_nat (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem assignment_sum_cons (c : Costs) (B : BTree) (x : Nat) (xs : List Nat)
    (seen : List Bool → Nat) :
    ((assignments c B (x::xs)).map (weight seen)).sum =
      ((sites B).map (fun e => if placementCost c B x e =
          listMin ((sites B).map (placementCost c B x))
        then (2*seen e+1) * ((assignments c B xs).map
          (weight (Function.update seen e (seen e+1)))).sum else 0)).sum := by
  simp only [assignments, List.map_flatMap, List.map_map, sum_flatMap_nat,
    Function.comp_def, weight]
  simp_rw [sum_map_mul]
  unfold minimizing
  simpa only [decide_eq_true_iff] using sum_filter_map (sites B)
    (fun e => decide (placementCost c B x e = listMin ((sites B).map (placementCost c B x))))
    (fun e => (2*seen e+1) * ((assignments c B xs).map
      (weight (Function.update seen e (seen e+1)))).sum)

/-- Count every attaining extension by grouping actual insertion sites by their original regions. -/
theorem state_exact_count (c : Costs) (B T : BTree)
    (origin : List Bool → List Bool) (seen : List Bool → Nat)
    (inv : RegionInv B T origin seen) (xs : List Nat) (fresh : Fresh T xs) :
    ((grow T xs).filter (fun U => retained B U c = retained B T c + remaining c B xs)).length =
      ((assignments c B xs).map (weight seen)).sum := by
  induction xs generalizing T origin seen with
  | nil => simp [grow, remaining, assignments, weight]
  | cons x xs ih =>
    let best := listMin ((sites B).map (placementCost c B x))
    let tailWeight := fun e => ((assignments c B xs).map
      (weight (Function.update seen e (seen e+1)))).sum
    let F := fun e => if placementCost c B x e = best then tailWeight e else 0
    have hx : x ∉ anchorSet T := fresh.2 x (by simp)
    have branch (p : List Bool) (hp : p ∈ sites T) :
        ((grow (insertAt T p x) xs).filter (fun U =>
          retained B U c = retained B T c + remaining c B (x::xs))).length = F (origin p) := by
      have nextInv := regionInv_step B T origin seen inv x hx p hp
      have nextFresh := fresh.tail_insert p hp
      by_cases equal : placementCost c B x (origin p) = best
      · have target : retained B T c + remaining c B (x::xs) =
            retained B (insertAt T p x) c + remaining c B xs := by
          rw [retained_increment c B T origin seen inv x hx p hp]
          simp only [remaining, List.map_cons, List.sum_cons]
          change _ + (best + _) = _
          rw [equal]
          omega
        rw [target]
        simpa only [F, if_pos equal, tailWeight] using
          ih (insertAt T p x) (fun q => origin (originSite T p q))
            (Function.update seen (origin p) (seen (origin p)+1)) nextInv nextFresh
      · have none (U : BTree) (hU : U ∈ grow (insertAt T p x) xs) :
            retained B U c ≠ retained B T c + remaining c B (x::xs) := by
          have h := (state_projection c B (insertAt T p x)
            (fun q => origin (originSite T p q))
            (Function.update seen (origin p) (seen (origin p)+1)) nextInv xs nextFresh).1 U hU
          rw [retained_increment c B T origin seen inv x hx p hp] at h
          have hm := placement_min_le c B x (origin p) (inv.2.1 p hp)
          intro heq
          simp only [remaining, List.map_cons, List.sum_cons] at heq h
          dsimp [best] at equal
          omega
        have empty : ((grow (insertAt T p x) xs).filter (fun U =>
            retained B U c = retained B T c + remaining c B (x::xs))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro U hU
          simpa only [decide_eq_true_iff] using none U hU
        simp only [empty, List.length_nil, F, if_neg equal]
    calc
      ((grow T (x::xs)).filter (fun U =>
          retained B U c = retained B T c + remaining c B (x::xs))).length =
          ((sites T).map (fun p => F (origin p))).sum := by
        simp only [grow, List.filter_flatMap, List.length_flatMap]
        congr 1
        apply List.map_congr_left
        exact branch
      _ = ((sites B).map (fun e => (2*seen e+1) * F e)).sum := by
        rw [sum_fibres (sites T) (sites B) (sites_nodup B) origin inv.2.1 F]
        congr 1
        apply List.map_congr_left
        intro e he
        rw [inv.2.2.1 e he]
      _ = ((assignments c B (x::xs)).map (weight seen)).sum := by
        rw [assignment_sum_cons]
        congr 1
        apply List.map_congr_left
        intro e he
        dsimp [F, tailWeight, best]
        split <;> simp_all

theorem projection_exact_count (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs) :
    ((grow B xs).filter (fun T => retained B T c = bound c B xs)).length =
      ((assignments c B xs).map (weight (fun _ => 0))).sum := by
  have h := state_exact_count c B B id (fun _ => 0) (regionInv_initial B) xs
    (proper_fresh B xs valid)
  have same : ((grow B xs).filter (fun T => retained B T c = bound c B xs)) =
      ((grow B xs).filter (fun T => retained B T c = retained B B c + remaining c B xs)) := by
    apply List.filter_congr
    intro T hT
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff, retained_self, bound, remaining]
    exact decide_eq_true_iff
  rw [same]
  exact h

end BackboneSearch
