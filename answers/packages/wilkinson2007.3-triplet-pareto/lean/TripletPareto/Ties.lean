module

public import TripletPareto.Dominance

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev TieRow := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def tieRows : List TieRow :=
  [(648787752194674432,955889055034388225,792905114024152845,576729054349418539,
    936823523377569827,792905132045254703,3641586705542921),
   (648622865715826432,955889087246642945,792773172628819725,576547679223300135,
    936823555589824547,792773190649921583,54059752728694533),
   (720846420491759664,1027946624326300161,792905114040929805,576729054080987179,
    1008881110704713763,792905132045254703,3641585447270921),
   (720697986422624304,1027946624326791681,792773172645596685,576547674928398375,
    1008881110705205283,792773190649921583,54059731405178373),
   (40796661946052608,347903119247733249,49803963486236683,36292989303656013,
    58687855023228485,49803994159645775,3641585447270921),
   (40691821626585088,347903136293384705,49734144497872907,36170629796201543,
    58687872068879941,49734175171281999,864692225282863107),
   (45300295408357200,352406683492495105,49803963754668043,36292989286879053,
    63191450204704581,49803994159645775,3641586705542921),
   (45212952953816400,352406683492755201,49734144766304267,36170625501299783,
    63191450204964677,49734175171281999,864692189044629507),
   (2831994060840848,310185489330257665,3113537757904903,2268844634705805,
    3949998383349641,3113475622602895,54059752728694533),
   (2826840100108688,310185489330273025,3109414589300743,2261630599624843,
    3949998383365001,3109352453998735,864692225282863107),
   (2550388618100736,309903961153806849,3113533463003143,2268844651482765,
    3668523758955145,3113475622602895,54059731405178373),
   (2544205375143936,309903962160439809,3109410294398983,2261630868056203,
    3668524765588105,3109352453998735,864692189044629507)]

def tieCheck (G : List Nat) (r : TieRow) : Bool :=
  let (w,i,j,k,a,b,t) := r
  let F := packedScore G
  let check (u v y : Nat) :=
    digitsLE G.length (355 * F w + pack (fun _ => 16) G)
      (94 * F u + 120 * F v + 100 * F k + 24 * F y + 17 * F t +
        pack (fun z => if z = u then 120 else 0) G)
  decide (i ≠ j ∧ i ∈ G ∧ j ∈ G ∧ k ∈ G ∧ a ∈ G ∧ b ∈ G ∧ t ∈ G) &&
    digitsLE G.length (3 * F w) (F i + F j + F k) &&
    check i j a && check j i b

theorem verify_ties :
    (∀ w ∈ balancedPatterns, ∃ r ∈ tieRows, r.1 = w) ∧
    ∀ r ∈ tieRows, tieCheck (ballots 63) r = true := by
  decide +kernel

theorem tie_bounds (G : List Nat) (w i j k a b t : Nat)
    (h : tieCheck G (w,i,j,k,a,b,t) = true) :
    i ≠ j ∧ i ∈ G ∧ j ∈ G ∧ k ∈ G ∧ a ∈ G ∧ b ∈ G ∧ t ∈ G ∧
    ∀ v ∈ G, 3 * overlapBits v w ≤ overlapBits v i + overlapBits v j + overlapBits v k ∧
    355 * overlapBits v w + 16 ≤ 94 * overlapBits v i + 120 * overlapBits v j +
      100 * overlapBits v k + 24 * overlapBits v a + 17 * overlapBits v t +
      (if v = i then 120 else 0) ∧
    355 * overlapBits v w + 16 ≤ 94 * overlapBits v j + 120 * overlapBits v i +
      100 * overlapBits v k + 24 * overlapBits v b + 17 * overlapBits v t +
      (if v = j then 120 else 0) := by
  simp only [tieCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ne,hi,hj,hk,ha,hb,ht⟩,u⟩,z⟩,y⟩ := h
  refine ⟨ne,hi,hj,hk,ha,hb,ht,?_⟩
  simp only [packed_exact,pack_scale,← pack_add] at u z y
  have r : radix = 16777216 := rfl
  have x₁ := digit_comparison G _ _
    (fun v => by have := entry_bound v w; omega)
    (fun v => by have := entry_bound v i; have := entry_bound v j; have := entry_bound v k; omega) u
  have x₂ := digit_comparison G _ _
    (fun v => by have := entry_bound v w; omega)
    (fun v => by
      have := entry_bound v i; have := entry_bound v j; have := entry_bound v k
      have := entry_bound v a; have := entry_bound v t
      split <;> omega) z
  have x₃ := digit_comparison G _ _
    (fun v => by have := entry_bound v w; omega)
    (fun v => by
      have := entry_bound v i; have := entry_bound v j; have := entry_bound v k
      have := entry_bound v b; have := entry_bound v t
      split <;> omega) y
  exact fun v hv => ⟨x₁ v hv,x₂ v hv,x₃ v hv⟩

theorem tie_profile (P : List Tree) (p : ∀ s ∈ P, preserves 63 s)
    (w i j k a b t : Nat) (h : tieCheck (ballots 63) (w,i,j,k,a,b,t) = true) :
    let F := profilePoints P
    3 * F w ≤ F i + F j + F k ∧
    355 * F w + 16 * P.length ≤ 94 * F i + 120 * F j + 100 * F k + 24 * F a + 17 * F t +
      120 * (P.map patternOf).count i ∧
    355 * F w + 16 * P.length ≤ 94 * F j + 120 * F i + 100 * F k + 24 * F b + 17 * F t +
      120 * (P.map patternOf).count j := by
  induction P with
  | nil => simp [profilePoints]
  | cons x xs ih =>
    have u := ih (fun s m => p s (by simp [m]))
    obtain ⟨_,_,_,_,_,_,_,all⟩ := tie_bounds _ _ _ _ _ _ _ _ h
    obtain ⟨s₁,s₂,s₃⟩ := all _ (in_ballots (p x (by simp)))
    simp only [profilePoints,List.map_cons,List.sum_cons,List.length_cons,List.count_cons,
      beq_iff_eq] at u ⊢
    have scale (u : Nat) : (if patternOf x = u then 120 else 0) =
        120 * (if patternOf x = u then 1 else 0) := by split <;> rfl
    rw [scale] at s₂ s₃
    omega

/-- `thm:inputs` An optimal violator on at most six labels forces optimal input patterns of positive frequency. -/
theorem optimal_inputs (M : Mask) (m : M ∈ smallMasks) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, preserves M s) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2))
    (mx : ∀ u, completeTree M u → agreement P u ≤ agreement P t) :
    ∃ u ∈ P, ∃ v ∈ P, patternOf u ≠ patternOf v ∧
      agreement P u = agreement P t ∧ agreement P v = agreement P t ∧
      2 * P.length ≤ 15 * (P.map patternOf).count (patternOf u) ∧
      2 * P.length ≤ 15 * (P.map patternOf).count (patternOf v) := by
  obtain ⟨rfl,mem,_⟩ := small_exception M m P ne p t c e mx
  obtain ⟨⟨w,i,j,k,a,b,z⟩,hm,r⟩ := verify_ties.1 _ mem
  have h := verify_ties.2 _ hm
  change w = patternOf t at r
  subst w
  obtain ⟨ij,hi,hj,hk,ha,hb,hz,_⟩ := tie_bounds _ _ _ _ _ _ _ _ h
  have bound (u) (hu : u ∈ ballots 63) : profilePoints P u ≤ agreement P t := by
    obtain ⟨s,hs,rfl⟩ := realize_ballot hu
    rw [decode_profile]
    exact mx s hs.1
  have bi := bound i hi
  have bj := bound j hj
  have bk := bound k hk
  have ba := bound a ha
  have bb := bound b hb
  have bz := bound z hz
  have th := tie_profile P p _ _ _ _ _ _ _ h
  simp only [decode_profile] at th
  have len : 0 < P.length := List.length_pos_iff.mpr ne
  have mi : 0 < (P.map patternOf).count i := by omega
  have mj : 0 < (P.map patternOf).count j := by omega
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp mi)
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp mj)
  refine ⟨u,mu,v,mv,ij,?_⟩
  rw [← decode_profile P u, ← decode_profile P v]
  omega

end
end TripletPareto
