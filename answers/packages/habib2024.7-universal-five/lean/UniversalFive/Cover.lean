module
public import UniversalFive.Spine
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T : Profile n} {X Y Z J : Finset (Fin n)} {f : Fin n → Fin n}
    {r : Fin n} {h L k : ℕ}

def Sparse (T : Profile n) (A E : Finset (Fin n)) :=
  ∀ V, Cluster T V → (E ∩ V).card = 0 → (A ∩ V).card ≤ 1

theorem PathSet.mark {A : Finset (Fin n)} (p : PathSet T A) :
    ∃ E, E.card ≤ 2 ∧ Sparse T A E := by
  rcases p with s|⟨x,hx,y,hy,ne,block⟩
  · exact ⟨∅,by simp,fun _ _ _ => (card_le_card inter_subset_left).trans s⟩
  refine ⟨{x,y},by simp [ne],?_⟩
  intro V hv empty
  have e := card_eq_zero.mp empty
  have u : x ∉ V := by
    intro i
    have : x ∈ ({x,y} : Finset (Fin n)) ∩ V := mem_inter.mpr ⟨by simp,i⟩
    simp [e] at this
  have v : y ∉ V := by
    intro i
    have : y ∈ ({x,y} : Finset (Fin n)) ∩ V := mem_inter.mpr ⟨by simp,i⟩
    simp [e] at this
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨i,j⟩ := mem_inter.mp ha
  obtain ⟨o,p⟩ := mem_inter.mp hb
  by_contra ab
  exact block a i b o (hv j p u v ab ne)

theorem Sparse.sub {A B E : Finset (Fin n)} (h : Sparse T A E) (ba : B ⊆ A) :
    Sparse T B E :=
  fun V v e => (card_le_card (inter_subset_inter_right ba)).trans (h V v e)

def Cover (T : Profile n) (X Y : Finset (Fin n)) (h k : ℕ) :=
  ∃ g : Fin n → Fin n, (∀ x ∈ Y, g x ∈ X) ∧ (∀ i, Avoid T (Slice Y g i) k) ∧
    ∀ A ⊆ Y, Apart g A → ∀ E, Sparse T A E → A.card ≤ 1 + h * (E ∩ X).card

theorem Cover.use (u : Cover T X Y h k) (ht : binary T) :
    Avoid T Y ((1+2*h)*k) := by
  obtain ⟨g,_,parts,hg⟩ := u
  refine group_bound g (Dendro.comb n) ?_ parts ht
  intro A sub sep m
  obtain ⟨E,he,s⟩ := (path_comb sep m).mark
  have cap : (E ∩ X).card ≤ 2 := (card_le_card inter_subset_left).trans he
  exact (hg A sub sep E s).trans (by rw [mul_comm 2]; gcongr)

theorem Cover.base (ys : Y ⊆ X) (sm : X.card ≤ 1) (hk : 0 < k) : Cover T X Y h k := by
  have sz := (card_le_card ys).trans sm
  exact ⟨id, fun _ e => ys e,
    fun _ => cheap ((card_filter_le _ _).trans (sz.trans hk)),
    fun _ sub _ _ _ => le_trans ((card_le_card sub).trans sz) (Nat.le_add_right _ _)⟩

theorem gather (ht : binary T) (hn : n ≤ 2^L) (chain : Chain T X f)
    (sub : Y ⊆ X) (parts : ∀ i ∈ Y.image f, Avoid T (Slice Y f i) k) :
    Avoid T Y ((2*L+4)*k) := by
  obtain ⟨D,cap⟩ := balanced hn
  refine group_bound f D ?_ ?_ ht
  · intro A s af m
    exact short_path ht af cap (chain A (s.trans sub) af).1 m
  · intro i
    by_cases e : i ∈ Y.image f
    · exact parts i e
    rw [slice_out e]
    apply cheap; simp

theorem merge_cover (ht : binary T) (cl : Clade T r X) (ys : Y ⊆ X)
    (f : Fin n → Fin n) (J : Finset (Fin n)) (big : Avoid T (Y.filter fun x => f x ∉ J) k)
    (parts : ∀ i ∈ J, Cover T (Slice X f i) (Slice Y f i) h k) :
    Cover T X Y (h+J.card) k := by
  let Z := Y.filter fun x => f x ∉ J
  have get (i : Fin n) : ∃ g : Fin n → Fin n, i ∈ J →
      (∀ x ∈ Slice Y f i, g x ∈ Slice X f i) ∧ (∀ j, Avoid T (Slice (Slice Y f i) g j) k) ∧
      ∀ A ⊆ Slice Y f i, Apart g A → ∀ E, Sparse T A E →
        A.card ≤ 1 + h * (E ∩ Slice X f i).card := by
    by_cases e : i ∈ J
    · obtain ⟨g,c⟩ := parts i e
      exact ⟨_,fun _ => c⟩
    exact ⟨id,fun j => (e j).elim⟩
  choose g hg using get
  let u (x : Fin n) := if e : Z.Nonempty then e.choose else x
  have hu (x) (i : x ∈ Z) : u x ∈ Z := by
    have e : Z.Nonempty := ⟨x,i⟩
    simp only [u,dite_eq_left e]
    exact e.choose_spec
  let w (x : Fin n) := if f x ∈ J then g (f x) x else u x
  have prop (x) (i : x ∈ Y) : w x ∈ X ∧ (f (w x) ∈ J ↔ f x ∈ J) ∧
      (f x ∈ J → f (w x) = f x) := by
    by_cases e : f x ∈ J
    · obtain ⟨a,b⟩ := slice_mem.mp ((hg _ e).1 x (slice_mem.mpr ⟨i,rfl⟩))
      simp [w,e,a,b]
    obtain ⟨a,b⟩ := mem_filter.mp (hu x (mem_filter.mpr ⟨i,e⟩))
    simp [w,e,b,ys a]
  refine ⟨w,fun x i => (prop x i).1,?_,?_⟩
  · intro j
    by_cases e : f j ∈ J
    · apply ((hg _ e).2.1 j).mono _ le_rfl
      intro x ix
      obtain ⟨i,rfl⟩ := slice_mem.mp ix
      have a := (prop x i).2.1.mp e
      have b := (prop x i).2.2 a
      exact slice_mem.mpr ⟨slice_mem.mpr ⟨i,b.symm⟩,by rw [b]; simp [w,a]⟩
    apply big.mono _ le_rfl
    intro x ix
    obtain ⟨i,rfl⟩ := slice_mem.mp ix
    exact mem_filter.mpr ⟨i,mt (prop x i).2.1.mpr e⟩
  · intro A s af E sparse
    by_cases empty : (E ∩ X).card = 0
    · have sub : A ⊆ X := s.trans ys
      have b := sparse X (cl.cluster ht) empty
      rw [inter_eq_left.mpr sub] at b
      omega
    have rest : (A.filter fun x => f x ∉ J).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨c,d⟩ := mem_filter.mp hy
      have e : Z.Nonempty := ⟨x,mem_filter.mpr ⟨s a,b⟩⟩
      exact af a c (by simp [w,b,d,u,e])
    have each (i) (e : i ∈ J) : (Slice A f i).card ≤ 1 + h * (Slice (E ∩ X) f i).card := by
      have eq : Slice (E ∩ X) f i = E ∩ Slice X f i := by
        ext x
        simp only [slice_mem,mem_inter,and_assoc]
      rw [eq]
      refine (hg i e).2.2 _ (slice_sub s f i) ?_ _ (sparse.sub (filter_subset _ _))
      intro a b ia ib v
      obtain ⟨ha,ea⟩ := slice_mem.mp ia
      obtain ⟨hb,eb⟩ := slice_mem.mp ib
      apply af ha hb
      simp only [w,ea,eb,e,↓reduceIte,v]
    have total := sum_le_sum each
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,← mul_sum] at total
    unfold Slice at total
    rw [sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at total
    have tot := card_filter_add_card_filter_not (s := A) (fun x => f x ∈ J)
    have e := Nat.mul_le_mul_left h (card_filter_le (E ∩ X) fun x => f x ∈ J)
    have g := Nat.mul_le_mul_left J.card (by omega : 1 ≤ (E ∩ X).card)
    rw [add_mul]
    omega

end UniversalFive
