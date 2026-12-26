module
public import DriftDistance.Main
public import DriftDistance.Link
public noncomputable section

namespace DriftDistanceChallenge
open DriftDistance
open scoped BigOperators Classical

theorem quadratic_identity (T t xy xz yz : ℝ) (ht : 0<t) (hT : t<T) :
    scoreC T t xy xz yz=(xy+xz+yz)/(2*(2*T-t/2))+
        (T-t)/(t*(2*T-t/2))*yz := by
  exact DriftDistance.quadratic_identity T t xy xz yz ht hT

theorem closest_pair (T t a b S : ℝ) (ht : 0<t) (hT : t<T) :
    S/(2*(2*T-t/2))+(T-t)/(t*(2*T-t/2))*a≤
      S/(2*(2*T-t/2))+(T-t)/(t*(2*T-t/2))*b ↔ a≤b := by
  exact DriftDistance.closest_pair T t a b S ht hT

theorem exact_factor {X : Type*} (p : X → ℝ) (S : X → X → ℝ) (v : Obs X)
    (hp : ∀ x,0<p x) (i : I) :
    exact p S v i=p v.x*p v.y*p v.z*pairScore p S (v.left i) (v.right i) := by
  exact DriftDistance.exact_factor p S v hp i

theorem independent_loci {X : Type*} {m : ℕ} (p : Fin m → X → ℝ) (S : Fin m → X → X → ℝ)
    (v : Fin m → Obs X) (hp : ∀ j x,0<p j x) (i : I) :
    (∏ j,exact (p j) (S j) (v j) i)=
      (∏ j,p j (v j).x*p j (v j).y*p j (v j).z)*
      (∏ j,pairScore (p j) (S j) ((v j).left i) ((v j).right i)) := by
  exact DriftDistance.independent_loci p S v hp i

theorem offdiag_range {X : Type*} [DecidableEq X] (K : X → X → ℝ) (hk : ∀ i j,0≤K i j)
    (x y : X) (ne : x≠y) : 1<dist K x y ∧ dist K x y≤2 := by
  exact DriftDistance.offdiag_range K hk x y ne

theorem metric_properties {X : Type*} [DecidableEq X] (K : X → X → ℝ) (hk : ∀ i j,0≤K i j)
    (symm : ∀ i j,K i j=K j i) : proper (dist K) ∧ ∀ x y z,dist K x z≤dist K x y+dist K y z := by
  exact DriftDistance.metric_properties K hk symm

theorem distinct_winners {X : Type*} [DecidableEq X] (p : X → ℝ) (S : X → X → ℝ)
    (hp : ∀ x,0<p x) (hS : ∀ i j,0≤S i j) (v : Obs X)
    (xy : v.x≠v.y) (xz : v.x≠v.z) (yz : v.y≠v.z) :
    distanceWinners (dist (pairScore p S)) v=likelihoodWinners p S v := by
  exact DriftDistance.distinct_winners p S hp hS v xy xz yz

theorem forced_pair {X : Type*} (d : X → X → ℝ) (hd : proper d) (x y : X) (ne : x≠y) :
    distanceWinners d ⟨x,y,y⟩={0} := by
  exact DriftDistance.forced_pair d hd x y ne

theorem all_equal {X : Type*} (p : X → ℝ) (S d : X → X → ℝ) (x : X) :
    distanceWinners d ⟨x,x,x⟩=Finset.univ ∧ likelihoodWinners p S ⟨x,x,x⟩=Finset.univ := by
  exact DriftDistance.all_equal p S d x

theorem universal_metric_iff {X : Type*} [DecidableEq X] (p : X → ℝ) (S : X → X → ℝ)
    (hp : ∀ x,0<p x) (hS : ∀ i j,0≤S i j) (symm : ∀ i j,S i j=S j i) :
    (∃ d : X → X → ℝ,proper d ∧ (∀ x y z,d x z≤d x y+d y z) ∧
      ∀ v,distanceWinners d v⊆likelihoodWinners p S v) ↔
      ∀ x y,x≠y → (0:I)∈likelihoodWinners p S ⟨x,y,y⟩ := by
  exact DriftDistance.universal_metric_iff p S hp hS symm

theorem radical_order (A B z : ℤ) (hA : 0≤A) (hB : 0≤B) :
    0≤radSign A B z ↔ (z:ℝ)≤Real.sqrt A-Real.sqrt B := by
  exact DriftDistance.radical_order A B z hA hB

theorem same_count_obstruction :
    let v : Obs (Count 6) := ⟨1,2,2⟩
    Pr (3 : Count 6) 2 1 v 1/Pr (3 : Count 6) 2 1 v 0=(17759683/17008750:ℚ) ∧
    Pr (3 : Count 6) 2 1 v 0<Pr (3 : Count 6) 2 1 v 1 ∧
    Pr (3 : Count 6) 2 1 v 1=Pr (3 : Count 6) 2 1 v 2 := by
  exact DriftDistance.same_count_obstruction

theorem four_reduction (r : Count 6) :
    (success r 2 1 chordOut-success r 2 1 kurOut=fourGap r false) ∧
    (let W := fun v => best (Pr r 2 1 v)
     agreement r 2 1 chordOut W-agreement r 2 1 kurOut W=fourGap r true) := by
  exact DriftDistance.four_reduction r

theorem success_reversal :
    success (1 : Count 6) 2 1 chordOut-success (1 : Count 6) 2 1 kurOut=
      (11803308490625/914039610015744:ℚ) ∧
    success (3 : Count 6) 2 1 chordOut-success (3 : Count 6) 2 1 kurOut=
      (-181984975/15479341056:ℚ) := by
  exact DriftDistance.success_reversal

theorem agreement_reversal :
    let W := fun (r : Count 6) v => best (Pr r 2 1 v)
    agreement (1 : Count 6) 2 1 chordOut (W 1)-agreement (1 : Count 6) 2 1 kurOut (W 1)=
      (20151572040625/514147280633856:ℚ) ∧
    agreement (3 : Count 6) 2 1 chordOut (W 3)-agreement (3 : Count 6) 2 1 kurOut (W 3)=
      (-6167305925/156728328192:ℚ) := by
  exact DriftDistance.agreement_reversal

theorem profiled_reversal :
    let gap := fun r : Count 14 =>
      agreement r 2 1 chordOut (fun v => best (profiled v))-
      agreement r 2 1 kurOut (fun v => best (profiled v))
    (37113/1000000:ℚ)<gap 1 ∧ gap 1<37114/1000000 ∧
    (-1611/1000000:ℚ)<gap 7 ∧ gap 7< -1610/1000000 := by
  exact DriftDistance.profiled_reversal

theorem affinity_formula {N : ℕ} (i j : Count N) :
    affinitySq i j = (conjScore i j).1 + Real.sqrt (conjScore i j).2 :=
  DriftDistance.affinity_formula i j

theorem chord_order {N : ℕ} (v : Obs (Count N)) (i : I) :
    i ∈ chordOut v ↔ ∀ j, affinitySq (v.left j) (v.right j) ≤ affinitySq (v.left i) (v.right i) :=
  DriftDistance.chord_order v i

theorem kur_frequency {N : ℕ} (hN : 0 < N) (i j : Count N) :
    let p := (i.val:ℚ)/N
    let q := (j.val:ℚ)/N
    (p-q)^2/(p+q) + ((1-p)-(1-q))^2/((1-p)+(1-q)) = kur i j / N :=
  DriftDistance.kur_frequency hN i j

theorem limit_policy (q : Policy) (hq : Stochastic q) (hit : Bool) :
    payout q 3 hit + payout q 2 hit ≤ (limitSum hit : ℝ) :=
  DriftDistance.limit_policy q hq hit

theorem benchmark_gap (hit : Bool) :
    benchmark hit 3 chordOut + benchmark hit 2 kurOut = limitSum hit + margin hit :=
  DriftDistance.benchmark_gap hit

theorem no_uniform_rule (q : Policy) (hq : Stochastic q) (hit : Bool) :
    payout q 3 hit + (margin hit:ℝ)/2 ≤ benchmark hit 3 chordOut ∨
    payout q 2 hit + (margin hit:ℝ)/2 ≤ benchmark hit 2 kurOut :=
  DriftDistance.no_uniform_rule q hq hit

theorem nuisance_sets (v : Trial) :
    best (ages 2 v) = best (Pr 2 2 1 v) ∧ best (unknownRoot v) = best (Pr 2 3 1 v) :=
  DriftDistance.nuisance_sets v

theorem profiled_rule (q : Policy) (hq : Stochastic q) :
    let U := fun v => best (unknownRoot v)
    let V := fun v => best (ages 2 v)
    refPay q 3 U + (margin true:ℝ)/2 ≤ agreement 2 3 1 chordOut U ∨
    refPay q 2 V + (margin true:ℝ)/2 ≤ agreement 2 2 1 kurOut V :=
  DriftDistance.profiled_rule q hq

end DriftDistanceChallenge
