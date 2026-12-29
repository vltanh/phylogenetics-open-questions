module

public import MasnHardness.Reservations
public import MasnHardness.Extract
public import MasnHardness.Objective

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {M F : Finset (Triple q)} {e f : Triple q}
  {a : Token q t} {i : Slot q} {c : Axis}
variable {A B C : Set (Point q t)} {x y z : Point q t}
  {s l r : Form (Token q t)} {hq : 0 < q} {h : DegreeThree M}
open Point

def schedule (h : DegreeThree M) (R : List (Slot q)) (L : List (Triple q)) :=
  L.map (parcel (t:=t) h) ++ (R.drop L.length).map pair

def plan (h : DegreeThree M) (t : ℕ) (R : List (Slot q)) (L : List (Triple q)) :=
  comb (schedule h R L) (tailForm q t 0)

inductive Runs : List (Slot q) → Point q t → Prop
  | nil : Runs [] (.trail 0)
  | cons (i : Slot q) (R : List (Slot q)) : Runs R (Point.next i) → Runs (i::R) (.spine i)

lemma drops_run (i : Slot q) : Runs ((steps q).drop i.val) (spine i : Point q t) := by
  rw [steps_drop]
  apply Runs.cons
  unfold Point.next
  split
  next g =>
    rw [← adv_eq g]
    exact drops_run (advance i)
  next g =>
    obtain rfl := last_eq g
    rw [Fin.val_last,steps_end]
    exact .nil
termination_by q-i.val
decreasing_by rw [adv_eq (i:=i) (by assumption)];omega

def independent (L : List (Triple q)) :=
  L.Pairwise fun e f => ∀ c, port e c ≠ port f c

variable {R : List (Slot q)} {L : List (Triple q)}

lemma realize_plan (hq : 0 < q) (h : DegreeThree M) (runs : Runs R x)
    (nr : R.Nodup) (ok : independent L) (size : L.length ≤ R.length) :
    Span (board hq t) (free R L) x (plan h t R L) := by
  induction runs generalizing L with
  | nil =>
    have m := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
    subst L
    exact trail_route hq 0
  | cons i R _ ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nr
    cases L with
    | nil =>
      have P := ih n ok (Nat.zero_le _)
      have sub : ([] : List (Triple q)) ⊆ [] := List.Subset.refl _
      exact .fork (spine_free _ _) (board_step (by simp [output])) (board_step (by simp [output]))
        (bank_sub sub) (free_mono sub) (bank_fresh ne (by simp)) (seat_pair _ _) P
    | cons e L =>
      obtain ⟨d,k⟩ := List.pairwise_cons.mp ok
      have P := ih n k (Nat.le_of_succ_le_succ size)
      have sub : [e] ⊆ e::L := by simp
      have omitHead : L ⊆ e::L := List.subset_cons_of_subset _ (List.Subset.refl _)
      have fresh : ∀ x ∈ [e], ∀ f ∈ L, ∀ c, port x c ≠ port f c := by
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact d
      exact .fork (spine_free _ _) (board_step (by simp [output])) (board_step (by simp [output]))
        (bank_sub sub) (free_mono omitHead) (bank_fresh ne fresh) (seat_triple _ _ _ _) P

lemma plan_right (hq : 0 < q) (h : DegreeThree M) (ok : independent L) (size : L.length ≤ q) :
    realizes (board hq t) (plan h t (steps q) L) := by
  have r : Runs (steps q) (spine 0 : Point q t) := by
    simpa using (drops_run (t:=t) (0 : Slot q))
  exact (realize_plan hq h r (List.nodup_finRange _) ok (by simp [steps];omega)).anywhere

lemma plan_left (h : DegreeThree M) (sub : L.Sublist M.toList) :
    realizes (canonical (base h t) (base_sound h t)) (plan h t (steps q) L) := by
  have u := (sub.map (parcel (t:=t) h)).append ((List.drop_sublist L.length (steps q)).map pair)
  have v : (schedule (t:=t) h (steps q) L).Sublist (menu h) :=
    u.trans (List.sublist_append_left _ _)
  exact ((Fits.pick v (tailForm q t 0)).span (base_sound h t) (Form.contains_self _)).anywhere

lemma plan_score (g : (plan h t (steps q) L).sound) (size : L.length ≤ q) :
    (plan h t (steps q) L).tags.card = t+2+2*(q+1)+L.length := by
  rw [plan] at g ⊢
  rw [comb_card g,tail_tags,guard_card]
  simp [schedule,List.sum_append,List.map_map,Function.comp_def,parcel_card,pair_card,
    List.sum_replicate,steps]
  omega

lemma ordered_match (sub : F ⊆ M) (ok : Matching F) :
    ∃ L : List (Triple q), L.Sublist M.toList ∧ independent L ∧ L.length = F.card := by
  let L := M.toList.filter fun e => decide (e ∈ F)
  have k : L.Sublist M.toList := List.filter_sublist
  have n := k.nodup M.nodup_toList
  have eq : L.toFinset = F := by
    ext e
    simp only [L,List.mem_toFinset,List.mem_filter,mem_toList,decide_eq_true_eq]
    exact and_iff_right_of_imp (fun h => sub h)
  have m : ∀ e ∈ L, e ∈ F := by rw [← eq]; simp
  exact ⟨L,k,n.pairwise_of_forall_ne (fun x hx y hy ne =>
    matching_iff.mp ok _ (m _ hx) _ (m _ hy) ne),
    (List.toFinset_card_of_nodup n).symm.trans (congrArg card eq)⟩

lemma tree_lower (hq : 0 < q) (h : DegreeThree M) (t : ℕ) :
    t+2+2*(q+1)+MatchingOpt M ≤ treeOpt (canonical (base h t) (base_sound h t)) (board hq t) := by
  obtain ⟨F,u,v,w⟩ := matching_max M
  obtain ⟨L,m,d,k⟩ := ordered_match u v
  have p := k.trans_le (matching_card v)
  have g := plan_right (t:=t) hq h d p
  have r := opt_bound (plan_left h m) g
  rwa [plan_score g.at_start.sound p,k,w] at r

/-- `thm:board` The comb and the routing network realize the matching offset for every admissible guard length. -/
theorem Proof.board_score {q : ℕ} {M : Finset (Triple q)} (hq : 0 < q) (h : DegreeThree M)
    (t : ℕ) (tail : 11*(q+1) ≤ t+2+2*(q+1)) :
    AgreementOpt (canonical (base h t) (base_sound h t)) (board hq t) =
      t+2+2*(q+1)+MatchingOpt M := by
  rw [Proof.span_opt]
  exact le_antisymm (opt_upper (tree_upper hq h t tail)) (tree_lower hq h t)

end
end MasnHardnessChallenge
