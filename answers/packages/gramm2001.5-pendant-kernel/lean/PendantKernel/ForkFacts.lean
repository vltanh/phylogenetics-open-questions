module
public import PendantKernel.Displayed
public import PendantKernel.CertificateRestriction
@[expose] public section
namespace PendantKernel

theorem valid_fork (M X : Finset Nat) (R A : Tree) (hR : valid M R) (hA : valid X A)
    (dis : Disjoint M X) : valid (M ∪ X) (.fork R A) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨hR.1,hA.1,?_⟩
    intro x hx y hy heq
    subst y
    have hxM : x ∈ M := by rw [← hR.2]; simpa using hx
    have hxX : x ∈ X := by rw [← hA.2]; simpa using hy
    exact Finset.disjoint_left.mp dis hxM hxX
  · simp only [leaves,List.toFinset_append,hR.2,hA.2]

theorem restrict_identity (keep : Nat → Bool) (T : Tree)
    (hk : ∀ x ∈ leaves T, keep x = true) : restrict keep T = some T := by
  induction T with
  | tip x => simp [restrict,hk x (by simp [leaves])]
  | fork A B hA hB =>
    rw [restrict,hA (fun x hx => hk x (by simp [leaves,hx])),
      hB (fun x hx => hk x (by simp [leaves,hx]))]
    rfl

theorem restrict_empty (keep : Nat → Bool) (T : Tree)
    (hk : ∀ x ∈ leaves T, keep x = false) : restrict keep T = none := by
  induction T with
  | tip x => simp [restrict,hk x (by simp [leaves])]
  | fork A B hA hB =>
    rw [restrict,hA (fun x hx => hk x (by simp [leaves,hx])),
      hB (fun x hx => hk x (by simp [leaves,hx]))]
    rfl

theorem restrict_fork_left (M X : Finset Nat) (R A : Tree) (hR : valid M R) (hA : valid X A)
    (dis : Disjoint M X) : restrict (fun x => decide (x ∈ M)) (.fork R A) = some R := by
  classical
  have left := restrict_identity (fun x => decide (x ∈ M)) R (by
    intro x hx
    have hm : x ∈ M := by rw [← hR.2]; simpa using hx
    simpa using hm)
  have right := restrict_empty (fun x => decide (x ∈ M)) A (by
    intro x hx
    have hxX : x ∈ X := by rw [← hA.2]; simpa using hx
    have hn : x ∉ M := fun h => Finset.disjoint_left.mp dis h hxX
    simpa using hn)
  rw [restrict,left,right]
  rfl

theorem side_absent (T : Tree) (q s : Finset Nat) (z : Nat) (hz : z ∈ s)
    (absent : z ∉ (leaves T).toFinset) : side q s T = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [side_any,List.any_eq_true,decide_eq_true_iff] at h
  obtain ⟨C,hC,heq⟩ := h
  have zi : z ∈ q ∩ C := heq.symm ▸ hz
  exact absent (clades_subset T C hC (Finset.mem_inter.mp zi).2)

theorem side_local (T : Tree) (q s : Finset Nat) :
    side q s T = side (q ∩ (leaves T).toFinset) s T := by
  apply Bool.eq_iff_iff.mpr
  simp only [side_any,List.any_eq_true,decide_eq_true_iff]
  apply exists_congr
  intro C
  apply and_congr_right
  intro hC
  have heq : (q ∩ (leaves T).toFinset) ∩ C = q ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    have hm : x ∈ C → x ∈ (leaves T).toFinset := fun hx => clades_subset T C hC hx
    tauto
  rw [heq]

theorem apart_fork_inside (M X : Finset Nat) (R A : Tree) (hR : valid M R) (hA : valid X A)
    (dis : Disjoint M X) (q s : Finset Nat) (qM : q ⊆ M) (qc : q.card = 4)
    (ss : s ⊆ q) (sc : s.card = 2) : apart (.fork R A) q s = apart R q s := by
  have hs : s.Nonempty := Finset.card_pos.mp (by rw [sc]; omega)
  have hc : (q\s).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset ss,qc,sc]; omega)
  exact apart_restrict q s hs hc (fun x => decide (x ∈ M))
    (fun x hx => by simpa using qM hx) (.fork R A) R (restrict_fork_left M X R A hR hA dis)

theorem apart_fork_three (M X : Finset Nat) (R A : Tree) (hR : valid M R) (hA : valid X A)
    (dis : Disjoint M X) (a b c o : Nat) (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M)
    (ho : o ∈ X) (nd : [a,b,c].Nodup) :
    apart (.fork R A) {a,b,c,o} {a,b} = close R a b c := by
  classical
  have neq : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using nd
  have noM : o ∉ M := fun h => Finset.disjoint_left.mp dis h ho
  have aX : a ∉ X := fun h => Finset.disjoint_left.mp dis ha h
  have bX : b ∉ X := fun h => Finset.disjoint_left.mp dis hb h
  have cX : c ∉ X := fun h => Finset.disjoint_left.mp dis hc h
  have ao : a ≠ o := by intro h; subst o; exact noM ha
  have bo : b ≠ o := by intro h; subst o; exact noM hb
  have co : c ≠ o := by intro h; subst o; exact noM hc
  let q : Finset Nat := {a,b,c,o}
  have qCard : q.card = 4 := by simp [q,neq.1,neq.2.1,neq.2.2,ao,bo,co]
  have qRoot : q ∩ (leaves (.fork R A)).toFinset = q := by
    apply Finset.inter_eq_left.mpr
    simp only [leaves,List.toFinset_append,hR.2,hA.2,q,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_union_left _ ha,Finset.mem_union_left _ hb,
      Finset.mem_union_left _ hc,Finset.mem_union_right _ ho⟩
  have qR : q ∩ (leaves R).toFinset = {a,b,c} := by
    rw [hR.2]
    ext x
    simp only [q,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have comp : q\{a,b} = {c,o} := by
    ext x
    simp only [q,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have qne : q ≠ {a,b} := by
    intro h
    have heq := congrArg Finset.card h
    rw [qCard] at heq
    simpa [neq.1] using heq
  have qne' : q ≠ {c,o} := by
    intro h
    have heq := congrArg Finset.card h
    rw [qCard] at heq
    simpa [co] using heq
  have sideR : side q {a,b} R = close R a b c := by
    rw [side_local R q {a,b},qR]
    exact (close_eq_side R a b c nd).symm
  have sideA : side q {a,b} A = false := side_absent A q {a,b} a (by simp) (by simpa [hA.2] using aX)
  have compR : side q {c,o} R = false := side_absent R q {c,o} o (by simp) (by simpa [hR.2] using noM)
  have compA : side q {c,o} A = false := side_absent A q {c,o} c (by simp) (by simpa [hA.2] using cX)
  rw [apart_eq_side,comp]
  change ((decide (q ∩ (leaves (.fork R A)).toFinset = {a,b}) || side q {a,b} R || side q {a,b} A) ||
    (decide (q ∩ (leaves (.fork R A)).toFinset = {c,o}) || side q {c,o} R || side q {c,o} A)) = _
  simp only [qRoot,qne,qne',decide_false,Bool.false_or,sideR,sideA,compR,compA,Bool.or_false]

end PendantKernel
