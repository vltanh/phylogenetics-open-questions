module
public import PendantKernel.PairBasics
public import PendantKernel.GraftClades
@[expose] public section
namespace PendantKernel

theorem root_clade (T : Tree) : (leaves T).toFinset ∈ clades T := by
  cases T <;> simp [clades,leaves]

theorem apart_lift (R T : Tree) (inc : ∀ C ∈ clades R, C ∈ clades T)
    (q s : Finset Nat) (h : apart R q s = true) : apart T q s = true := by
  obtain ⟨C,hC,heq⟩ := (apart_iff R q s).mp h
  exact (apart_iff T q s).mpr ⟨C,inc C hC,heq⟩

theorem quartet_complete_pair (q : Finset Nat) (hq : q.card = 4)
    (a b : Nat) (ha : a ∈ q) (hb : b ∈ q) (hab : a ≠ b) :
    ∃ c d, [a,b,c,d].Nodup ∧ q = {a,b,c,d} := by
  have sub : ({a,b} : Finset Nat) ⊆ q := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨ha,hb⟩
  have hc : (q\{a,b}).card = 2 := by rw [Finset.card_sdiff_of_subset sub,hq]; simp [hab]
  obtain ⟨c,d,hcd,heq⟩ := Finset.card_eq_two.mp hc
  have hcm : c ∈ q\{a,b} := by rw [heq]; simp
  have hdm : d ∈ q\{a,b} := by rw [heq]; simp
  have hcne : c ≠ a ∧ c ≠ b := by simpa using (Finset.mem_sdiff.mp hcm).2
  have hdne : d ≠ a ∧ d ≠ b := by simpa using (Finset.mem_sdiff.mp hdm).2
  refine ⟨c,d,?_,?_⟩
  · simp [hab,hcd,Ne.symm hcne.1,Ne.symm hcne.2,Ne.symm hdne.1,Ne.symm hdne.2]
  · calc
      q = {a,b} ∪ (q\{a,b}) := (Finset.union_sdiff_of_subset sub).symm
      _ = _ := by rw [heq]; ext x; simp [or_comm,or_left_comm,or_assoc]

theorem certified_three (V M : Finset Nat) (Q : Table) (R T : Tree)
    (wf : wellFormed V Q) (good : Certified V M Q R)
    (inc : ∀ C ∈ clades R, C ∈ clades T)
    (a b c o : Nat) (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M)
    (nd : [a,b,c].Nodup) (ho : o ∈ V\M) :
    apart T {a,b,c,o} (Q {a,b,c,o}) = true := by
  classical
  rcases good with ⟨sub,card,Rvalid,inside,trip,pair,uniform⟩
  let q : Finset Nat := {a,b,c,o}
  have distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using nd
  have ao : a ≠ o := by intro h; subst a; exact (Finset.mem_sdiff.mp ho).2 ha
  have bo : b ≠ o := by intro h; subst b; exact (Finset.mem_sdiff.mp ho).2 hb
  have co : c ≠ o := by intro h; subst c; exact (Finset.mem_sdiff.mp ho).2 hc
  have qcard : q.card = 4 := by simp [q,distinct.1,distinct.2.1,distinct.2.2,ao,bo,co]
  have qsub : q ⊆ V := by
    simp only [q, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨sub.le ha,sub.le hb,sub.le hc,(Finset.mem_sdiff.mp ho).1⟩
  have w := wf q (Finset.mem_powersetCard.mpr ⟨qsub,qcard⟩)
  have choosePair (i j l : Nat) (hi : i ∈ M) (hj : j ∈ M) (hl : l ∈ M)
      (hnd : [i,j,l].Nodup) (hij : i ≠ j) (eqQ : q = {i,j,l,o})
      (sameQ : same Q q i j) : apart T q (Q q) = true := by
    have closeR : close R i j l = true := (trip i hi j hj l hl hnd o ho).mp
      (by simpa only [← eqQ] using sameQ)
    obtain ⟨C,hC,hiC,hjC,hlC⟩ := (close_iff R i j l).mp closeR
    have hCM : C ⊆ M := by simpa only [Rvalid.2] using clades_subset R C hC
    have hoC : o ∉ C := fun h => (Finset.mem_sdiff.mp ho).2 (hCM h)
    have hInter : q ∩ C = {i,j} := by
      rw [eqQ]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      aesop
    exact apart_pair_clade T q (Q q) qcard w.2 w.1 i j
      (by rw [eqQ]; simp) (by rw [eqQ]; simp) hij sameQ C (inc C hC) hInter
  have somePair : same Q q a b ∨ same Q q a c ∨ same Q q b c := by
    unfold same
    tauto
  rcases somePair with hab | hac | hbc
  · exact choosePair a b c ha hb hc nd distinct.1 rfl hab
  · apply choosePair a c b ha hc hb (by simp [distinct.1,distinct.2.1,Ne.symm distinct.2.2])
      distinct.2.1 ?_ hac
    ext x; simp [q,or_comm,or_left_comm,or_assoc]
  · apply choosePair b c a hb hc ha (by simp [Ne.symm distinct.1,Ne.symm distinct.2.1,distinct.2.2])
      distinct.2.2 ?_ hbc
    ext x; simp [q,or_comm,or_left_comm,or_assoc]

theorem certified_repeated (V M : Finset Nat) (Q : Table) (R T : Tree)
    (wf : wellFormed V Q) (good : Certified V M Q R)
    (inc : ∀ C ∈ clades R, C ∈ clades T) (q : Finset Nat)
    (hq : q ∈ V.powersetCard 4) (many : 2 ≤ (q ∩ M).card) :
    apart T q (Q q) = true := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (q ∩ M).card)
  obtain ⟨c,d,nd,heq⟩ := quartet_complete_pair q (Finset.mem_powersetCard.mp hq).2
    a b (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab
  have aM := (Finset.mem_inter.mp ha).2
  have bM := (Finset.mem_inter.mp hb).2
  have cV : c ∈ V := (Finset.mem_powersetCard.mp hq).1 (by rw [heq]; simp)
  have dV : d ∈ V := (Finset.mem_powersetCard.mp hq).1 (by rw [heq]; simp)
  by_cases cM : c ∈ M <;> by_cases dM : d ∈ M
  · apply apart_lift R T inc q (Q q)
    apply good.2.2.2.1 q
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,(Finset.mem_powersetCard.mp hq).2⟩
    rw [heq]
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨aM,bM,cM,dM⟩
  · rw [heq]
    exact certified_three V M Q R T wf good inc a b c d aM bM cM
      (nd.sublist (by simp)) (Finset.mem_sdiff.mpr ⟨dV,dM⟩)
  · have qeq : q = {a,b,d,c} := by rw [heq]; ext x; simp [or_comm,or_left_comm,or_assoc]
    rw [qeq]
    have n3 : [a,b,d].Nodup := nd.sublist (by simp)
    exact certified_three V M Q R T wf good inc a b d c aM bM dM n3
      (Finset.mem_sdiff.mpr ⟨cV,cM⟩)
  · have cd : c ≠ d := by simpa [and_assoc] using nd.of_cons.of_cons
    have sameQ := good.2.2.2.2.2.1 a aM b bM hab c
      (Finset.mem_sdiff.mpr ⟨cV,cM⟩) d (Finset.mem_sdiff.mpr ⟨dV,dM⟩) cd
    have w := wf q hq
    have rootM : M ∈ clades T := by rw [← good.2.2.1.2]; exact inc _ (root_clade R)
    have inter : q ∩ M = {a,b} := by
      rw [heq]
      ext x
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      aesop
    exact apart_pair_clade T q (Q q) (Finset.mem_powersetCard.mp hq).2 w.2 w.1 a b
      (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab
      (by simpa only [same, ← heq] using sameQ) M rootM inter

end PendantKernel
