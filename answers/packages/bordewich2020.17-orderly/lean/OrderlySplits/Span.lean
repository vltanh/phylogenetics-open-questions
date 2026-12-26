module
public import OrderlySplits.Pivot
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

abbrev Edges (α : Type*) [Fintype α] [DecidableEq α] :=
  ↥(Finset.powersetCard 2 (univ : Finset α))

theorem edge_count (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (Edges α) = Nat.choose (Fintype.card α) 2 := by
  unfold Edges
  rw [Fintype.card_coe,card_powersetCard,card_univ]

theorem edge_pair (e : Edges α) : ∃ x y : α, x ≠ y ∧ e.val = {x,y} :=
  card_eq_two.mp (mem_powersetCard.mp e.property).2

def fstEnd (e : Edges α) := (edge_pair e).choose
def sndEnd (e : Edges α) := (edge_pair e).choose_spec.choose

theorem ends_eq (e : Edges α) : e.val = {fstEnd e,sndEnd e} :=
  (edge_pair e).choose_spec.choose_spec.2

def vector (A : Finset α) : Edges α → ℝ := fun e => cut A (fstEnd e) (sndEnd e)

theorem vector_at (e : Edges α) (h : e.val = {x,y}) (A : Finset α) :
    vector A e = cut A x y := by
  have t := (ends_eq e).symm.trans h
  have m : fstEnd e ∈ ({x,y} : Finset α) := by rw [← t];simp
  have n : sndEnd e ∈ ({x,y} : Finset α) := by rw [← t];simp
  have z : fstEnd e ≠ sndEnd e := (edge_pair e).choose_spec.choose_spec.1
  unfold vector
  simp only [mem_insert,mem_singleton] at m n
  rcases m with m|m <;> rcases n with n|n <;> rw [m,n] at z ⊢ <;> first | contradiction | exact cut_symm ..

theorem point {ι β γ : Type*} [AddCommMonoid γ] (j : β) (s : Finset ι) (f : ι → β → γ) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := Finset.sum_apply j s f

theorem independent.edges (h : independent F) :
    LinearIndependent ℝ (fun i : F => vector i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g l
  apply Fintype.linearIndependent_iff.mp h g
  funext x y
  simp only [point,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  by_cases n : x = y
  · simp [n]
  let e : Edges α := ⟨{x,y},mem_powersetCard.mpr ⟨subset_univ _,card_pair n⟩⟩
  have k := congrFun l e
  simpa only [point,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    vector_at e (show e.val = {x,y} from rfl)] using k

theorem basis.expand (h : basis F) (U : Finset α) :
    ∃ w : F → ℝ, ∀ x y, (∑ i : F, w i * cut i.val x y) = cut U x y := by
  have k := h.2.1.edges.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_coe,Module.finrank_pi,edge_count,h.2.2])
  have v : vector U ∈ Submodule.span ℝ (Set.range (fun i : F => vector i.val)) := by
    rw [k];trivial
  obtain ⟨w,t⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp v
  refine ⟨w,?_⟩
  intro x y
  by_cases n : x = y
  · simp [n]
  let e : Edges α := ⟨{x,y},mem_powersetCard.mpr ⟨subset_univ _,card_pair n⟩⟩
  simpa only [point,Pi.smul_apply,smul_eq_mul,
    vector_at e (show e.val = {x,y} from rfl)] using congrFun t e

def discrepancy (x y : α) (B C T : Finset α) : ℝ :=
  (∑ b ∈ B, (cut T x b - cut T y b)) - ∑ c ∈ C, (cut T x c - cut T y c)

omit [Fintype α] in
theorem discrepancy_formula (x y : α) (B C T : Finset α) (h : B.card = C.card) :
    discrepancy x y B C T =
    ((if x ∈ T then 1 else 0 : ℝ) - if y ∈ T then 1 else 0) *
      (2 * (((C ∩ T).card : ℝ) - (B ∩ T).card)) := by
  have q (x : α) (D : Finset α) :
      (∑ b ∈ D, cut T x b) =
      if x ∈ T then (↑D.card : ℝ) - (D ∩ T).card else (↑(D ∩ T).card : ℝ) := by
    have e (b : α) : cut T x b = if x ∈ T then 1 - (if b ∈ T then 1 else 0)
        else if b ∈ T then 1 else 0 := by unfold cut;grind
    simp only [e,sum_ite_irrel,sum_sub_distrib,sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
  simp only [discrepancy,sum_sub_distrib,q,h]
  split_ifs <;> ring

theorem basis.distinguish (h : basis F) (ne : x ≠ y) (a : x ∉ B) (b : x ∉ C)
    (c : y ∉ B) (m : B.Nonempty) (d : Disjoint B C) (k : B.card = C.card) :
    ∃ T ∈ F, ¬(x ∈ T ↔ y ∈ T) ∧ (B ∩ T).card ≠ (C ∩ T).card := by
  obtain ⟨z,i⟩ := m
  let U : Finset α := {x,z}
  have m1 : B ∩ U = {z} := by ext;simp only [U,mem_inter,mem_insert,mem_singleton];grind
  have m2 : C ∩ U = ∅ := by
    have := disjoint_left.mp d i
    ext;simp only [U,mem_inter,mem_insert,mem_singleton,notMem_empty];grind
  have hx : x ∈ U := by simp [U]
  have hy : y ∉ U := by simp only [U,mem_insert,mem_singleton];grind
  have r : discrepancy x y B C U ≠ 0 := by
    rw [discrepancy_formula x y _ _ _ k,m1,m2]
    norm_num [hx,hy]
  by_contra! n
  obtain ⟨w,e⟩ := h.expand U
  have s : discrepancy x y B C U = ∑ i : F, w i * discrepancy x y B C i.val := by
    unfold discrepancy
    simp only [← e,mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm (s := B),sum_comm (s := B),sum_comm (s := C),sum_comm (s := C)]
  apply r
  rw [s]
  apply sum_eq_zero
  intro j _
  rw [discrepancy_formula x y _ _ _ k]
  by_cases f : x ∈ j.val ↔ y ∈ j.val
  · simp [f]
  simp [n j.val j.property (by tauto)]

theorem basis.separate (h : basis F) {w : α} (n : x ≠ y) (m : z ≠ w)
    (a : x ≠ z) (b : x ≠ w) (c : y ≠ z) :
    ∃ T ∈ F, ¬(x ∈ T ↔ y ∈ T) ∧ ¬(z ∈ T ↔ w ∈ T) := by
  obtain ⟨T,i,t,k⟩ := h.distinguish (B := {z}) (C := {w}) n (by simp [a]) (by simp [b])
    (by simp [c]) (by simp) (by simp [m]) (by simp)
  refine ⟨T,i,t,fun f => k ?_⟩
  by_cases q : z ∈ T
  · simp [q,f.mp q]
  simp [q,mt f.mpr q]

end OrderlySplits
