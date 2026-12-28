module

public import TripletHardness.Main
public import TripletHardness.UnweightedDefs

@[expose] public section

namespace TripletHardness.Unweighted

/-- A fixed pair has only one first separating coordinate. -/
theorem first_split_unique {ι : Type} (N : GallCode ι) {x y : ι}
    {d e : Fin N.height} (hd : Before N d x y)
    (hd' : N.address x d ≠ N.address y d) (he : Before N e x y)
    (he' : N.address x e ≠ N.address y e) : d = e := by
  rcases lt_trichotomy d e with h | h | h
  · exact False.elim (hd' (he d h))
  · exact h
  · exact False.elim (he' (hd e h))

lemma local_displays {n m : ℕ} (N : GallCode (Leaf n m)) (e : Fin m)
    (x y out : Taxon (Fin n)) :
    Displays (localCode N e) x y out ↔
      Displays N (localLabel e x) (localLabel e y) (localLabel e out) := Iff.rfl

lemma displays_pair_symm {ι : Type} (N : GallCode ι) (x y z : ι) :
    Displays N x y z ↔ Displays N y x z := by
  constructor
  · rintro ⟨d,hxy,hxz,hp⟩
    exact ⟨d,before_symm hxy,before_trans (before_symm hxy) hxz,
      (port_pair_symm _ _ _).1 hp⟩
  · rintro ⟨d,hyx,hyz,hp⟩
    exact ⟨d,before_symm hyx,before_trans (before_symm hyx) hyz,
      (port_pair_symm _ _ _).1 hp⟩

lemma unordered_pair_eq {α : Type} [DecidableEq α] {a b c d : α} :
    ({a,b} : Finset α) = {c,d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    apply Set.pair_eq_pair_iff.mp
    simpa only [Finset.coe_pair] using congrArg (fun s : Finset α => (s : Set α)) h
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · ext x
      simp [or_comm]

lemma tripletDisplayed_pair {n m : ℕ} (N : GallCode (Leaf n m)) (x y z : Leaf n m) :
    TripletDisplayed N ({x,y},z) ↔ Displays N x y z := by
  constructor
  · rintro ⟨u,v,h,hd⟩
    rcases unordered_pair_eq.mp h with h | h
    · rcases h with ⟨rfl,rfl⟩
      exact hd
    · rcases h with ⟨rfl,rfl⟩
      exact (displays_pair_symm N _ _ _).1 hd
  · exact fun h => ⟨x,y,rfl,h⟩

/-- No repeated taxon occurs inside any generated triplet. -/
theorem observation_proper {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (x : Fin m × Fin 9) : ProperTriplet (observation A x) := by
  rcases x with ⟨e,i⟩
  have h := hA e
  fin_cases i <;> simp [observation,ProperTriplet,h]

/-- Distinct arc/clause positions give distinct unordered-cherry triplets. -/
theorem observation_injective {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    Function.Injective (observation A) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have he := hA e
  have hf := hA f
  fin_cases i <;> fin_cases j <;>
    simp_all [observation,Prod.mk.injEq,unordered_pair_eq] <;> aesop

/-- This is a set of exactly 9m distinct, unweighted, proper triplets. -/
theorem input_size_and_proper {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    (inputTriplets A).card = 9 * m ∧ ∀ t ∈ inputTriplets A, ProperTriplet t := by
  constructor
  · unfold inputTriplets
    rw [Finset.card_image_of_injective _ (observation_injective hA)]
    simp [Nat.mul_comm]
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨x,_,rfl⟩
    exact observation_proper hA x

lemma block_observation_score {n m : ℕ} (A : Arcs n m)
    (N : GallCode (Leaf n m)) (e : Fin m) :
    (∑ i : Fin 9, bit (TripletDisplayed N (observation A (e,i)))) = blockScore A N e := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp only [observation,Fin.val_succ,Fin.val_zero,Nat.reduceAdd,tripletDisplayed_pair]
  simp only [blockScore,anchorCount,guardCount,local_displays,localLabel]
  ring

/-- Indexed block arithmetic is exactly the unweighted set objective. -/
theorem inputScore_eq {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) : inputScore A N = targetScore A N := by
  classical
  unfold inputScore inputTriplets
  rw [Finset.sum_image]
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun e _ => block_observation_score A N e)
  · intro x _ y _ h
    exact observation_injective hA h

/-- The old two guards give a concrete index comparison at a specified gall. -/
lemma rank_at_gall_order {α : Type} {N : GallCode (Taxon α)} {d : Fin N.height}
    {s : Bool} {i j : ℕ} (hab : Before N d .a .b) (haz : Before N d .a .z)
    (ha : N.address .a d = some (s,i)) (hb : N.address .b d = some (s,j))
    (hz : N.address .z d = none) (hij : i < j) {u v : α}
    (hu : Good N u) (hv : Good N v) (hd : Displays N .z (.var v) (.var u)) :
    rankAt N d (.var u) < rankAt N d (.var v) := by
  rcases guarded_position hab haz ha hb hz hij hu with ⟨hua,iu,hpu,hui,huj⟩
  rcases guarded_position hab haz ha hb hz hij hv with ⟨hva,iv,hpv,hvi,hvj⟩
  have hzv := before_trans (before_symm haz) (before_symm hva)
  have hzu := before_trans (before_symm haz) (before_symm hua)
  have hs : ¬(N.address .z d = N.address (.var v) d ∧
      N.address .z d = N.address (.var u) d) := by simp [hz,hpv]
  have hp := (displays_at_split N d .z (.var v) (.var u) hzv hzu hs).1 hd
  rw [hz,hpv,hpu] at hp
  have hi := (bottom_order s iu iv).1 hp
  simpa [rankAt,hpu,hpv] using hi

/-- Every fully satisfied structural block synchronizes at the first split of
the same global pair a,c, regardless of its private leaves' other placements. -/
theorem common_rank {n m : ℕ} (A : Arcs n m) (N : GallCode (Leaf n m)) :
    ∃ r : Fin n → ℕ, ∀ e, BlockGood A N e →
      Displays (localCode N e) .z (.var (A.head e)) (.var (A.tail e)) →
      r (A.tail e) < r (A.head e) := by
  classical
  by_cases hex : ∃ e, BlockGood A N e
  · rcases hex with ⟨e0,h0⟩
    rcases scaffold_gall (localCode N e0) h0.1 with
      ⟨d0,s0,t0,i0,j0,k0,hab0,hac0,haz0,hst0,hij0,ha0,hb0,hc0,hz0⟩
    have sep0 : N.address .a d0 ≠ N.address .c d0 := by
      change (localCode N e0).address .a d0 ≠ (localCode N e0).address .c d0
      rw [ha0,hc0]
      intro h
      exact hst0 (congrArg Prod.fst (Option.some.inj h))
    refine ⟨fun v => rankAt N d0 (.var v), ?_⟩
    intro e he hdata
    rcases scaffold_gall (localCode N e) he.1 with
      ⟨d,s,t,i,j,k,hab,hac,haz,hst,hij,ha,hb,hc,hz⟩
    have sep : N.address .a d ≠ N.address .c d := by
      change (localCode N e).address .a d ≠ (localCode N e).address .c d
      rw [ha,hc]
      intro h
      exact hst (congrArg Prod.fst (Option.some.inj h))
    have hdd : d = d0 := first_split_unique N hac sep hac0 sep0
    subst d
    exact rank_at_gall_order hab haz ha hb hz hij he.2.1 he.2.2 hdata
  · refine ⟨fun _ => 0, ?_⟩
    intro e he _
    exact False.elim (hex ⟨e,he⟩)

lemma block_repair {n m : ℕ} (A : Arcs n m) (N : GallCode (Leaf n m))
    (r : Fin n → ℕ)
    (hr : ∀ e, BlockGood A N e →
      Displays (localCode N e) .z (.var (A.head e)) (.var (A.tail e)) →
      r (A.tail e) < r (A.head e)) (e : Fin m) :
    blockScore A N e ≤ 8 + bit (r (A.tail e) < r (A.head e)) := by
  classical
  have ha4 := anchorCount_le (localCode N e)
  have hu2 := guardCount_le (localCode N e) (A.tail e)
  have hv2 := guardCount_le (localCode N e) (A.head e)
  have hq := bit_le_one (Displays (localCode N e) .z (.var (A.head e)) (.var (A.tail e)))
  have ho := bit_nonnegative (r (A.tail e) < r (A.head e))
  by_cases hs : Scaffold (localCode N e)
  · by_cases hu : Good (localCode N e) (A.tail e)
    · by_cases hv : Good (localCode N e) (A.head e)
      · have ha := anchorCount_eq hs
        have hu' := good_guardCount hu
        have hv' := good_guardCount hv
        have hd := bit_mono (hr e ⟨hs,hu,hv⟩)
        unfold blockScore
        linarith
      · have hv' := bad_guardCount hv
        unfold blockScore
        linarith
    · have hu' := bad_guardCount hu
      unfold blockScore
      linarith
  · have ha := bad_anchorCount (localCode N e) hs
    unfold blockScore
    linarith

theorem repair {n m : ℕ} (A : Arcs n m) (N : GallCode (Leaf n m)) :
    ∃ r : Fin n → ℕ, targetScore A N ≤ 8 * (m : ℚ) + sourceScore A r := by
  rcases common_rank A N with ⟨r,hr⟩
  refine ⟨r, ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => block_repair A N r hr e)
  simpa [targetScore,sourceScore,Finset.sum_add_distrib,mul_comm] using h

end TripletHardness.Unweighted
