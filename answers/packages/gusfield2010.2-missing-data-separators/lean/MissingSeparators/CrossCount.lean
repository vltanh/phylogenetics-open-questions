module

public import MissingSeparators.Crossing
public import MissingSeparators.CountDefs

@[expose] public section

namespace MissingSeparators

open Finset
open scoped Classical
variable {n : ℕ} {f g : Fin n → Bool} {S T : Set (Vertex n)}

def orderedBits (u : Fin n → Option Bool) : Choices n × Choices n :=
  (fun i => (u i).getD false,fun i => (u i).isSome)

theorem bit_injective : Function.Injective (orderedBits (n := n)) := by
  intro u v h
  funext i
  have a := congrFun (congrArg Prod.fst h) i
  have b := congrFun (congrArg Prod.snd h) i
  simp only [orderedBits] at a b
  cases su : u i <;> cases sv : v i <;> simp [su,sv] at a b ⊢
  exact a

def comparableBits (n : ℕ) : Finset (Choices n × Choices n) :=
  univ.image orderedBits

theorem comparable_mem (f g : Choices n) :
    (f,g) ∈ comparableBits n ↔ ¬∃ i, f i = true ∧ g i = false := by
  constructor
  · intro h
    obtain ⟨u,_,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rintro ⟨i,a,b⟩
    cases h : u i <;> simp [h] at a b
  · intro h
    let u (i : Fin n) := if g i then some (f i) else none
    refine mem_image.mpr ⟨u,mem_univ _,Prod.ext ?_ ?_⟩
    · funext i
      cases a : g i
      · have k := Bool.eq_false_iff.mpr (fun z => h ⟨i,z,a⟩)
        simp [u,orderedBits,a,k]
      · simp [u,orderedBits,a]
    · funext i
      cases a : g i <;> simp [u,orderedBits,a]

/-- `thm:count` Exact count of ordered crossing pairs among the branch choices. -/
theorem cross_count (n : ℕ) :
    (crossingPairs n).card + 2 * 3^n = 4^n + 2^n := by
  let A := comparableBits n
  let B := A.image Prod.swap
  let D := (univ : Finset (Choices n)).image (fun x => (x,x))
  have a : A.card = 3 ^ n := by
    rw [show A = univ.image orderedBits from rfl,card_image_of_injective _ bit_injective]
    simp
  have b : B.card = 3 ^ n := by
    rw [show B = A.image Prod.swap from rfl,card_image_of_injective _ Prod.swap_injective,a]
  have d : D.card = 2 ^ n := by
    have inj : Function.Injective (fun x : Choices n => (x,x)) :=
      fun _ _ e => (Prod.mk.inj e).1
    rw [show D = _ from rfl,card_image_of_injective _ inj]
    simp [Choices]
  have mem (f g : Choices n) : (f,g) ∈ B ↔ ¬∃ i, f i = false ∧ g i = true := by
    rw [show B = A.image Prod.swap from rfl,mem_image]
    have same : (∃ p ∈ A, Prod.swap p = (f,g)) ↔ (g,f) ∈ A := by
      constructor
      · rintro ⟨⟨u,v⟩,h,e⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact h
      · exact fun h => ⟨(g,f),h,rfl⟩
    rw [same,comparable_mem]
    simp only [and_comm]
  have ab : A ∩ B = D := by
    ext ⟨f,g⟩
    rw [mem_inter,comparable_mem,mem]
    constructor
    · rintro ⟨l,r⟩
      have eq : f = g := by
        funext i
        cases p : f i <;> cases q : g i
        · rfl
        · exact False.elim (r ⟨i,p,q⟩)
        · exact False.elim (l ⟨i,p,q⟩)
        · rfl
      exact mem_image.mpr ⟨f,mem_univ _,by rw [eq]⟩
    · intro h
      obtain ⟨u,_,e⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp
  let X (p : Choices n × Choices n) := Cross piAdj (cut p.1) (cut p.2)
  have eq : A ∪ B = univ.filter (fun p => ¬ X p) := by
    ext ⟨f,g⟩
    rw [mem_union,comparable_mem,mem,mem_filter]
    simp only [mem_univ,true_and,X,cross_iff,opposed]
    exact not_and_or.symm
  have p := card_union_add_card_inter A B
  rw [eq,ab,a,b,d] at p
  have tot := card_filter_add_card_filter_not (s := univ) X
  have full : (univ : Finset (Choices n × Choices n)).card = 4^n := by
    simp [Choices,← Nat.mul_pow]
  rw [full] at tot
  change (univ.filter X).card + _ = _
  omega

end MissingSeparators
