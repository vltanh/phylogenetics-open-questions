module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-! Counting lower bounds for the four-way partition property. -/
@[expose] public section
namespace MinimumDecisive
open Finset
variable {α : Type*} [DecidableEq α]

def Rainbow {k : ℕ} (c : α → Fin k) (U : Finset α) := ∀ i, ∃ x ∈ U, c x = i

def Tight (k : ℕ) (U : Finset α) (E : Finset (Finset α)) :=
  ∀ c : α → Fin k, Rainbow c U → ∃ F ∈ E, Rainbow c F

def link (v : α) (E : Finset (Finset α)) :=
  (E.filter (v ∈ ·)).image (fun F => F.erase v)

theorem link_tight {k : ℕ} {U : Finset α} {E : Finset (Finset α)} (h : Tight (k+1) U E)
    {v : α} (hv : v ∈ U) : Tight k (U.erase v) (link v E) := by
  classical
  intro c uses
  let d (x : α) : Fin (k+1) := if x = v then 0 else (c x).succ
  have surj : Rainbow d U := by
    intro i
    refine Fin.cases ⟨v,hv,by simp [d]⟩ (fun j => ?_) i
    obtain ⟨x,hx,col⟩ := uses j
    exact ⟨x,mem_of_mem_erase hx,by simp [d,(mem_erase.mp hx).1,col]⟩
  obtain ⟨F,hF,rf⟩ := h d surj
  obtain ⟨z,hz,zero⟩ := rf 0
  have zval : z = v := by
    by_contra ne
    simp [d,ne] at zero
  refine ⟨F.erase v,mem_image.mpr ⟨F,mem_filter.mpr ⟨hF,zval ▸ hz⟩,rfl⟩,?_⟩
  intro i
  obtain ⟨x,hx,xi⟩ := rf i.succ
  have ne : x ≠ v := by rintro rfl; exact Fin.succ_ne_zero i (by simpa [d] using xi.symm)
  exact ⟨x,mem_erase.mpr ⟨ne,hx⟩,by simpa [d,ne] using xi⟩

theorem link_uniform {k : ℕ} {U : Finset α} {E : Finset (Finset α)}
    (u : E ⊆ U.powersetCard (k+1)) (v : α) : link v E ⊆ (U.erase v).powersetCard k := by
  intro F hf
  obtain ⟨G,hG,rfl⟩ := mem_image.mp hf
  obtain ⟨mem,vin⟩ := mem_filter.mp hG
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp (u mem)
  exact mem_powersetCard.mpr ⟨erase_subset_erase _ sub,by simp [card_erase_of_mem vin,sz]⟩

theorem sum_link_sizes {k : ℕ} {U : Finset α} {E : Finset (Finset α)}
    (u : E ⊆ U.powersetCard k) : ∑ v ∈ U, (link v E).card = k * E.card := by
  classical
  have degree (v : α) : (link v E).card = (E.filter (v ∈ ·)).card := by
    apply card_image_of_injOn
    intro F hF G hG eq
    have fv := (mem_filter.mp hF).2
    have gv := (mem_filter.mp hG).2
    simpa [insert_erase fv,insert_erase gv] using congrArg (insert v) eq
  simp only [degree,card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _F ∈ E, k := by
      apply sum_congr rfl
      intro F hf
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp (u hf)
      rw [sum_boole]
      have eq : U.filter (· ∈ F) = F := by ext x; simp; exact fun hx => sub hx
      simp [eq,sz]
    _ = _ := by simp [Nat.mul_comm]

private theorem crossing_edge {U : Finset α} {E : Finset (Finset α)} (u : E ⊆ U.powersetCard 2)
    (h : Tight 2 U E) {S : Finset α} (ne : S.Nonempty) (sub : S ⊂ U) :
    ∃ y ∈ U, y ∉ S ∧ ∃ F ∈ E, y ∈ F ∧ F ⊆ insert y S := by
  classical
  let c (x : α) : Fin 2 := if x ∈ S then 0 else 1
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,yo⟩ := Finset.exists_of_ssubset sub
  obtain ⟨F,hF,rf⟩ := h c (by
    intro i
    fin_cases i
    · exact ⟨x,sub.subset hx,by simp [c,hx]⟩
    · exact ⟨y,hy,by simp [c,yo]⟩)
  obtain ⟨p,hp,cp⟩ := rf 0
  obtain ⟨q,hq,cq⟩ := rf 1
  have pin : p ∈ S := by by_contra b; simp [c,b] at cp
  have qout : q ∉ S := by intro b; simp [c,b] at cq
  have pq : p ≠ q := fun e => qout (e ▸ pin)
  obtain ⟨ground,sz⟩ := mem_powersetCard.mp (u hF)
  have eq : {p,q} = F := eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq)) (by simp [pq,sz])
  refine ⟨q,ground hq,qout,F,hF,hq,?_⟩
  rw [← eq]
  exact insert_subset (mem_insert_of_mem pin) (singleton_subset_iff.mpr (mem_insert_self ..))

theorem two_lower {U : Finset α} {E : Finset (Finset α)} (u : E ⊆ U.powersetCard 2)
    (h : Tight 2 U E) : U.card-1 ≤ E.card := by
  classical
  have grow (r : ℕ) (S : Finset α) (ne : S.Nonempty) (sub : S ⊆ U) (fuel : U.card-S.card ≤ r) :
      ∃ A ⊆ E, U.card ≤ S.card + A.card ∧ ∀ F ∈ A, ¬F ⊆ S := by
    induction r generalizing S with
    | zero => exact ⟨∅,empty_subset _,by simp; omega,by simp⟩
    | succ r ih =>
      by_cases eq : S = U
      · exact ⟨∅,empty_subset _,by simp [eq],by simp⟩
      obtain ⟨y,hy,yo,F,hF,yF,small⟩ := crossing_edge u h ne (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
      have size := card_insert_of_notMem yo
      obtain ⟨A,hA,ct,avoid⟩ := ih (insert y S) (insert_nonempty ..) (insert_subset hy sub) (by omega)
      have fa : F ∉ A := fun mem => avoid F mem small
      refine ⟨insert F A,insert_subset hF hA,by rw [card_insert_of_notMem fa]; omega,?_⟩
      intro T hT ht
      rcases mem_insert.mp hT with rfl | old
      · exact yo (ht yF)
      · exact avoid T old (ht.trans (subset_insert ..))
  by_cases hu : U.Nonempty
  · obtain ⟨x,hx⟩ := hu
    obtain ⟨A,sub,ct,_⟩ := grow U.card {x} (singleton_nonempty _) (singleton_subset_iff.mpr hx)
      (Nat.sub_le ..)
    have le := card_le_card sub
    simp at ct
    omega
  · simp [not_nonempty_iff_eq_empty.mp hu]

theorem three_lower {U : Finset α} {E : Finset (Finset α)} (u : E ⊆ U.powersetCard 3)
    (h : Tight 3 U E) : U.card*(U.card-2) ≤ 3*E.card := by
  calc
    _ = ∑ _v ∈ U, (U.card-2) := by simp
    _ ≤ ∑ v ∈ U, (link v E).card := by
      apply sum_le_sum
      intro v hv
      have bound := two_lower (link_uniform u v) (link_tight h hv)
      rwa [card_erase_of_mem hv,Nat.sub_sub] at bound
    _ = _ := sum_link_sizes u

/-- Keep the integer rounding at each vertex link. -/
theorem four_lower {U : Finset α} {E : Finset (Finset α)} (u : E ⊆ U.powersetCard 4)
    (h : Tight 4 U E) : U.card * (((U.card-1)*(U.card-3)+2)/3) ≤ 4 * E.card := by
  calc
    _ = ∑ _v ∈ U, (((U.card-1)*(U.card-3)+2)/3) := by simp
    _ ≤ ∑ v ∈ U, (link v E).card := by
      apply sum_le_sum
      intro v hv
      have bound := three_lower (link_uniform u v) (link_tight h hv)
      rw [card_erase_of_mem hv,Nat.sub_sub] at bound
      norm_num at bound
      omega
    _ = _ := sum_link_sizes u

def extendAt (v : α) (E H : Finset (Finset α)) := E ∪ H.image (insert v)

/-- Once the old taxon family is decisive, the entire cost of one new taxon is
    governed by the lower-uniformity partition problem on the old taxa. -/
theorem extension_iff {U : Finset α} {v : α} {E H : Finset (Finset α)}
    (out : v ∉ U) (oldUniform : E ⊆ U.powersetCard 4) (newUniform : H ⊆ U.powersetCard 3)
    (old : Tight 4 U E) : Tight 4 (insert v U) (extendAt v E H) ↔ Tight 3 U H := by
  classical
  have free {k : ℕ} {F : Finset α} (mem : F ∈ U.powersetCard k) : v ∉ F :=
    fun hv => out ((mem_powersetCard.mp mem).1 hv)
  constructor
  · intro full
    have l := link_tight full (mem_insert_self v U)
    rw [erase_insert out] at l
    suffices eq : link v (extendAt v E H) = H by rwa [eq] at l
    ext F
    constructor
    · intro hF
      obtain ⟨G,hg,rfl⟩ := mem_image.mp hF
      obtain ⟨covered,vin⟩ := mem_filter.mp hg
      rcases mem_union.mp covered with inOld | inNew
      · exact (free (oldUniform inOld) vin).elim
      · obtain ⟨T,hT,rfl⟩ := mem_image.mp inNew
        simpa [erase_insert (free (newUniform hT))] using hT
    · intro hF
      exact mem_image.mpr ⟨insert v F,mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hF),
        mem_insert_self ..⟩,erase_insert (free (newUniform hF))⟩
  · intro lower c uses
    by_cases four : Rainbow c U
    · obtain ⟨F,hF,r⟩ := old c four
      exact ⟨F,mem_union_left _ hF,r⟩
    · have absent : ∀ x ∈ U, c x ≠ c v := by
        intro x hx same
        apply four
        intro i
        obtain ⟨z,hz,col⟩ := uses i
        rcases mem_insert.mp hz with rfl | mem
        · exact ⟨x,hx,same.trans col⟩
        · exact ⟨z,mem,col⟩
      let e := finSuccAboveEquiv (c v)
      let d (x : α) : Fin 3 := if h : c x ≠ c v then e.symm ⟨c x,h⟩ else 0
      have three : Rainbow d U := by
        intro i
        obtain ⟨z,hz,col⟩ := uses (e i).val
        have neq : c z ≠ c v := col ▸ (e i).property
        have zv : z ≠ v := fun eq => neq (congrArg c eq)
        refine ⟨z,(mem_insert.mp hz).resolve_left zv,?_⟩
        have eq : (⟨c z,neq⟩ : {i : Fin 4 // i ≠ c v}) = e i := Subtype.ext col
        simp only [d,dite_eq_left neq,eq,Equiv.symm_apply_apply]
      obtain ⟨F,hF,rf⟩ := lower d three
      refine ⟨insert v F,mem_union_right _ (mem_image_of_mem _ hF),?_⟩
      intro i
      by_cases eq : i = c v
      · exact ⟨v,mem_insert_self ..,eq.symm⟩
      · let j := e.symm ⟨i,eq⟩
        obtain ⟨x,hx,col⟩ := rf j
        have nx := absent x ((mem_powersetCard.mp (newUniform hF)).1 hx)
        have cc : (⟨c x,nx⟩ : {i : Fin 4 // i ≠ c v}) = ⟨i,eq⟩ := e.symm.injective
          (by simpa only [d,dite_eq_left nx,j] using col)
        exact ⟨x,mem_insert_of_mem hx,congrArg Subtype.val cc⟩

theorem extension_card {U : Finset α} {v : α} {E H : Finset (Finset α)}
    (out : v ∉ U) (old : E ⊆ U.powersetCard 4) (new : H ⊆ U.powersetCard 3) :
    (extendAt v E H).card = E.card + H.card := by
  classical
  have no {k : ℕ} {F : Finset α} (mem : F ∈ U.powersetCard k) : v ∉ F :=
    fun hv => out ((mem_powersetCard.mp mem).1 hv)
  rw [extendAt,card_union_of_disjoint]
  · congr 1
    apply card_image_of_injOn
    intro F hf G hg eq
    simpa only [erase_insert (no (new hf)),erase_insert (no (new hg))] using congrArg (·.erase v) eq
  · apply disjoint_left.mpr
    rintro F hF hi
    obtain ⟨G,_,rfl⟩ := mem_image.mp hi
    exact no (old hF) (mem_insert_self ..)

end MinimumDecisive
