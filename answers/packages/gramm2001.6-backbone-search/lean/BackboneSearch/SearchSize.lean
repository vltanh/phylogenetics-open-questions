module
public import BackboneSearch.Counting

@[expose] public section
namespace BackboneSearch

def Clean (T : BTree) : Prop := (0::labs T).Nodup

theorem labs_insert_perm (B : BTree) (p : List Bool) (x : Nat) (hp : p ∈ sites B) :
    (labs (insertAt B p x)).Perm (labs B ++ [x]) := by
  induction B generalizing p with
  | tip y =>
    have h : p = [] := by simpa [sites] using hp
    subst p
    simp [insertAt, labs]
  | fork a b ha hb =>
    cases p with
    | nil => simp [insertAt, labs]
    | cons bit p =>
      cases bit with
      | false =>
        have hp' : p ∈ sites a := by simpa [sites] using hp
        have h := List.Perm.append_right (labs b) (ha p hp')
        have swap := List.Perm.append_left (labs a)
          (List.perm_append_comm (l₁ := [x]) (l₂ := labs b))
        exact h.trans (by simpa [labs, insertAt, List.append_assoc] using swap)
      | true =>
        have hp' : p ∈ sites b := by simpa [sites] using hp
        simpa [insertAt, labs, List.append_assoc] using
          List.Perm.append_left (labs a) (hb p hp')

theorem Clean.insert {T : BTree} (clean : Clean T) (p : List Bool) (hp : p ∈ sites T)
    (x : Nat) (hx : x ∉ anchorSet T) : Clean (insertAt T p x) := by
  have hx' : x ∉ 0::labs T := by simpa [anchorSet] using hx
  have nd : ((0::labs T) ++ [x]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨clean, by simp, ?_⟩
    intro a ha b hb hab
    have hbx : b = x := by simpa using hb
    subst b
    subst a
    exact hx' ha
  apply ((labs_insert_perm T p x hp).cons 0).nodup_iff.mpr
  simpa only [List.cons_append] using nd

theorem Clean.card {T : BTree} (clean : Clean T) :
    (anchorSet T).card = (labs T).length+1 := by
  simp only [anchorSet, ← List.toFinset_cons]
  rw [List.toFinset_card_of_nodup clean, List.length_cons]

theorem sites_length_add_one (T : BTree) : (sites T).length+1 = 2*(labs T).length := by
  induction T with
  | tip x => simp [sites, labs]
  | fork a b ha hb => simp [sites, labs]; omega

theorem Clean.sites_length {T : BTree} (clean : Clean T) :
    (sites T).length = 2*(anchorSet T).card-3 := by
  have h := sites_length_add_one T
  rw [clean.card]
  omega

theorem internal_unit_le (c : Costs) (unit : ∀ q s, c q s ≤ 1) (T : BTree) :
    internal c T ≤ (anchorSet T).card.choose 4 := by
  unfold internal
  calc
    _ ≤ ∑ q ∈ (anchorSet T).powersetCard 4, (1 : Nat) :=
      Finset.sum_le_sum (fun q _ => unit q _)
    _ = _ := by simp [Finset.card_powersetCard]

def branchProduct : Nat → Nat → Nat
  | _, 0 => 1
  | b, d+1 => (2*b-3)*branchProduct (b+1) d

theorem visit_positive (look : Bool) (c : Costs) (k : Nat) (T : BTree) (xs : List Nat) :
    1 ≤ visit look c k T xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [visit]
    split <;> split
    all_goals omega

theorem sum_map_le_of_mem (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem baseline_level_lower (c : Costs) (unit : ∀ q s, c q s ≤ 1)
    (T : BTree) (clean : Clean T) (xs : List Nat) (fresh : Fresh T xs)
    (d k : Nat) (hd : d ≤ xs.length) (budget : ((anchorSet T).card+d).choose 4 ≤ k) :
    branchProduct (anchorSet T).card d ≤ visit false c k T xs := by
  induction d generalizing T xs with
  | zero => simpa [branchProduct] using visit_positive false c k T xs
  | succ d ih =>
    cases xs with
    | nil => simp at hd
    | cons x xs =>
      have hx : x ∉ anchorSet T := fresh.2 x (by simp)
      have pass : internal c T ≤ k := (internal_unit_le c unit T).trans
        ((Nat.choose_le_choose 4 (by omega)).trans budget)
      have child (p : List Bool) (hp : p ∈ sites T) :
          branchProduct ((anchorSet T).card+1) d ≤ visit false c k (insertAt T p x) xs := by
        have hc : (anchorSet (insertAt T p x)).card = (anchorSet T).card+1 := by
          rw [anchorSet_insert T p x hp, Finset.card_insert_of_notMem hx]
        have h := ih (insertAt T p x) (clean.insert p hp x hx) xs (fresh.tail_insert p hp)
          (by simpa using Nat.le_of_succ_le_succ hd) (by simpa [hc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using budget)
        simpa only [hc] using h
      have hsum := sum_map_le_of_mem (sites T)
        (fun _ => branchProduct ((anchorSet T).card+1) d)
        (fun p => visit false c k (insertAt T p x) xs) child
      have hcst : ((sites T).map (fun _ => branchProduct ((anchorSet T).card+1) d)).sum =
          (sites T).length * branchProduct ((anchorSet T).card+1) d := by
        induction sites T with
        | nil => simp
        | cons p ps ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
      rw [hcst] at hsum
      rw [clean.sites_length] at hsum
      rw [visit]
      simp only [Bool.false_eq_true, ite_false, Nat.not_lt.mpr pass, branchProduct]
      exact hsum.trans (Nat.le_add_left _ _)


theorem prefix_step (n : Nat) (hn : 3 ≤ n) :
    prefixCount (n+1) = (2*n-3)*prefixCount n := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  subst n
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    (show prefixCount (m+4) = (2*(m+3)-3)*prefixCount (m+3) from rfl)

theorem prefix_factor (b d : Nat) (hb : 4 ≤ b) :
    prefixCount (b+d) = prefixCount b * branchProduct b d := by
  induction d generalizing b with
  | zero => simp [branchProduct]
  | succ d ih =>
    calc
      _ = prefixCount ((b+1)+d) := by congr 1; omega
      _ = prefixCount (b+1)*branchProduct (b+1) d := ih (b+1) (by omega)
      _ = _ := by rw [prefix_step b (by omega), branchProduct]; ring

theorem initial_spec : ∀ B ∈ initial, Clean B ∧ anchorSet B = Finset.range 4 := by
  simp only [initial, sites, insertAt, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.forall_mem_nil]
  simp only [Clean, anchorSet, labs]
  decide +kernel

theorem initial_length : initial.length = 3 := rfl

def outside (t : Nat) : List Nat := (List.range t).map (·+4)

theorem outside_length (t : Nat) : (outside t).length = t := by simp [outside]

theorem outside_fresh (t : Nat) (B : BTree) (hB : B ∈ initial) : Fresh B (outside t) := by
  constructor
  · exact List.Nodup.map (fun a b h => by omega) (List.nodup_range (n := t))
  · intro x hx
    rw [(initial_spec B hB).2]
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simp only [Finset.mem_range]
    omega

theorem outside_proper (t : Nat) (B : BTree) (hB : B ∈ initial) : proper B (outside t) := by
  have clean := (initial_spec B hB).1
  have fresh := outside_fresh t B hB
  constructor
  · change ((0::labs B) ++ outside t).Nodup
    apply List.nodup_append.mpr
    refine ⟨clean, fresh.1, ?_⟩
    intro a ha b hb hab
    subst b
    exact fresh.2 a hb (by simpa [anchorSet] using ha)
  · rw [(initial_spec B hB).2]
    decide +kernel

theorem baseline_initial_lower (c : Costs) (unit : ∀ q s, c q s ≤ 1)
    (t k r : Nat) (hr : 4 ≤ r) (hrt : r ≤ t+4) (hk : r.choose 4 ≤ k) :
    prefixCount r ≤ (initial.map (fun B => visit false c k B (outside t))).sum := by
  have each (B : BTree) (hB : B ∈ initial) :
      branchProduct 4 (r-4) ≤ visit false c k B (outside t) := by
    have card : (anchorSet B).card = 4 := by rw [(initial_spec B hB).2]; rfl
    have h := baseline_level_lower c unit B (initial_spec B hB).1 (outside t)
      (outside_fresh t B hB) (r-4) k (by rw [outside_length]; omega)
      (by simpa [card, Nat.add_sub_of_le hr] using hk)
    simpa only [card] using h
  have sum := sum_map_le_of_mem initial (fun _ => branchProduct 4 (r-4))
    (fun B => visit false c k B (outside t)) each
  have pref : prefixCount r = 3 * branchProduct 4 (r-4) := by
    have h := prefix_factor 4 (r-4) (by omega)
    simpa [Nat.add_sub_of_le hr, prefixCount] using h
  rw [List.map_const', List.sum_replicate_nat, initial_length] at sum
  rwa [pref]

end BackboneSearch
