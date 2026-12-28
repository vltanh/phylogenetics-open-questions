module
public import HomologyChoice.Ranking
public import HomologyChoice.Boundary
public import HomologyChoice.Transfer
public import HomologyChoice.Matches
public import HomologyChoice.Exchange
public import HomologyChoice.Benchmarks
public import HomologyChoice.Worksheet
public section

namespace HomologyChoiceChallenge
open HomologyChoice Finset Filter Topology
open scoped Classical

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem cutoff (p s : X → ℝ) (hp : law p) (α : ℝ) (ha : 0 ≤ α) (hb : α < 1) :
    ∃ c, (∃ x, s x = c) ∧ tails p s c ≤ α ∧ α < tails p s c + ties p s c :=
  HomologyChoice.cutoff p s hp α ha hb
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem size_test (p s : X → ℝ) (c r : ℝ) :
    mean p (test s c r) = tails p s c + r * ties p s c :=
  HomologyChoice.size_test p s c r
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem calibrate (p s : X → ℝ) (hp : law p) (α : ℝ) (ha : 0 ≤ α) (hb : α < 1) :
    ∃ c r, (∃ x, s x = c) ∧ threshold s (test s c r) c ∧ mean p (test s c r) = α :=
  HomologyChoice.calibrate p s hp α ha hb
end

section
variable {X Y I : Type} [Fintype X] [Fintype I]
theorem optimal (p q f g : X → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hf : rule f) (hg : rule g) (size : mean p g ≤ mean p f)
    (high : ∀ x, k * p x < q x → f x = 1)
    (low : ∀ x, q x < k * p x → f x = 0) :
    mean q g ≤ mean q f :=
  HomologyChoice.optimal p q f g k hk hf hg size high low
end

section
variable {X Y I : Type} [Fintype X] [Fintype I]
theorem equality (p q f g : X → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hf : rule f) (hg : rule g) (size : mean p g ≤ mean p f)
    (high : ∀ x, k * p x < q x → f x = 1)
    (low : ∀ x, q x < k * p x → f x = 0) :
    mean q g = mean q f ↔
      k * mean p g = k * mean p f ∧ ∀ x, q x ≠ k * p x → g x = f x :=
  HomologyChoice.equality p q f g k hk hf hg size high low
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem compatible (p q s r : X → ℝ) (hp : law p) (hq : law q)
    (pos : ∀ x, 0 < p x) (rat : ∀ x, q x = p x*r x)
    (ok : agrees r s) : optimalScore p q s :=
  HomologyChoice.compatible p q s r hp hq pos rat ok
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem necessary (p q s r : X → ℝ) (hp : law p) (hq : law q)
    (pos : ∀ x, 0 < p x) (rat : ∀ x, q x = p x*r x)
    (opt : optimalScore p q s) : agrees r s :=
  HomologyChoice.necessary p q s r hp hq pos rat opt
end

section
variable {X I : Type} [Fintype X] [Fintype I]
omit [Fintype X] in
theorem common_score (r : I → X → ℝ) :
    (∃ s, ∀ i, agrees (r i) s) ↔
      ∀ i j x y, r i x < r i y → r j x ≤ r j y :=
  HomologyChoice.common_score r
end

section
variable {I : Type} [Fintype I]
theorem attainable (c h : I → ℝ) (b v : ℝ) (hp : pair c h b v) :
    ∃ w, law w ∧ mean w c ≤ b ∧ mean w h = v :=
  HomologyChoice.attainable c h b v hp
end

section
variable {I : Type} [Fintype I]
theorem candidates (c h : I → ℝ) (b : ℝ) (feasible : ∃ i, c i ≤ b) :
    ∃ v, pair c h b v ∧ rival c h b v :=
  HomologyChoice.candidates c h b feasible
end

section
variable {I : Type} [Fintype I]
theorem supporting (c h : I → ℝ) (b v : ℝ) (hb : rival c h b v) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ i, h i ≤ v + r * (c i-b) :=
  HomologyChoice.supporting c h b v hb
end

section
variable {I : Type} [Fintype I]
theorem upper (c h : I → ℝ) (b v r : ℝ) (hr : 0 ≤ r)
    (line : ∀ i, h i ≤ v + r * (c i-b)) :
    ceilingAt c h b v :=
  HomologyChoice.upper c h b v r hr line
end

section
variable {I X : Type} [Fintype I] [Fintype X]
theorem envelope (c h : I → ℝ) (b : ℝ) (feasible : ∃ i, c i ≤ b) :
    ∃ v r, pair c h b v ∧ ceilingAt c h b v ∧ 0 ≤ r ∧ ∀ i, h i ≤ v + r * (c i-b) :=
  HomologyChoice.envelope c h b feasible
end

section
variable {I X : Type} [Fintype I] [Fintype X]
theorem compare_all (c h : I → ℝ) (d k : X → ℝ) (ε : ℝ)
    (free : ∃ i, c i = 0) (nn : ∀ x, 0 ≤ d x) :
    dominates c h d k ε ↔ ∀ r : ℝ, 0 ≤ r → ∀ x, ∃ i,
      k x - r*d x ≤ h i - r*c i + ε :=
  HomologyChoice.compare_all c h d k ε free nn
end

section
variable {I X : Type} [Fintype I] [Fintype X]
theorem compare_pure (c h : I → ℝ) (d k : X → ℝ) (ε : ℝ)
    (free : ∃ i, c i = 0) (nn : ∀ x, 0 ≤ d x) :
    dominates c h d k ε ↔ ∀ x, ∃ v, pair c h (d x) v ∧ k x ≤ v+ε :=
  HomologyChoice.compare_pure c h d k ε free nn
end

section
variable {I X : Type} [Fintype I] [Fintype X]
theorem edge (c h : I → ℝ) (b : ℝ) (i j : I)
    (left : c i < b) (right : b < c j) (up : h i ≤ h j)
    (support : ∀ k, (c j-c i)*(h k-h i) ≤ (h j-h i)*(c k-c i)) :
    let v := ((c j-b)*h i + (b-c i)*h j)/(c j-c i)
    pair c h b v ∧ ceilingAt c h b v :=
  HomologyChoice.edge c h b i j left right up support
end

section
variable {I X : Type} [Fintype I] [Fintype X]
theorem sharp_gap (c h : I → ℝ) (d k : X → ℝ) (δ : ℝ)
    (free : ∃ i, c i = 0) (nn : ∀ x, 0 ≤ d x)
    (cover : ∀ x, ∃ v, pair c h (d x) v ∧ k x ≤ v+δ)
    (x : X) (tight : ceilingAt c h (d x) (k x-δ)) :
    ∀ ε, dominates c h d k ε ↔ δ ≤ ε :=
  HomologyChoice.sharp_gap c h d k δ free nn cover x tight
end

section
variable {I X : Type} [Fintype I] [Fintype X]
theorem transfer (c h C H : I → ℝ) (d k D K : X → ℝ) (δ ρ η b : ℝ)
    (base : dominates c h d k δ) (hb : 0 < b) (hr : 0 ≤ ρ)
    (free : ∃ i, C i = 0 ∧ H i = 0)
    (cost : ∀ i, C i ≤ c i + ρ) (cost' : ∀ x, d x ≤ D x + ρ)
    (gain : ∀ i, h i ≤ H i + η) (gain' : ∀ x, K x ≤ k x + η)
    (w : X → ℝ) (hw : law w) (budget : mean w D ≤ b) :
    ∃ z, law z ∧ mean z C ≤ b ∧
      b/(b+2*ρ) * (mean w K - δ - 2*η) ≤ mean z H :=
  HomologyChoice.transfer c h C H d k D K δ ρ η b base hb hr free cost cost' gain gain' w hw budget
end

section
theorem bit_laws (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    law bitCost ∧ law (leftGain t) ∧ law (rightGain t) :=
  HomologyChoice.bit_laws t ht
end

section
theorem blend_value (t : ℝ) :
    rule blend ∧ mean bitCost blend = 1/20 ∧
      mean (leftGain t) blend = (2+19*t)/40 ∧ mean (rightGain t) blend = (2+19*t)/40 :=
  HomologyChoice.blend_value t
end

section
theorem blend_bound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (f : Bool × Bool → ℝ) (hf : rule f) (size : mean bitCost f ≤ 1/20) :
    min (mean (leftGain t) f) (mean (rightGain t) f) ≤ (2+19*t)/40 :=
  HomologyChoice.blend_bound t ht f hf size
end

section
theorem oracle (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∃ f, rule f ∧ mean bitCost f = 1/20 ∧ mean (leftGain t) f = (1+19*t)/20) ∧
    (∃ f, rule f ∧ mean bitCost f = 1/20 ∧ mean (rightGain t) f = (1+19*t)/20) ∧
    ∀ f, rule f → mean bitCost f ≤ 1/20 →
      max (mean (leftGain t) f) (mean (rightGain t) f) ≤ (1+19*t)/20 :=
  HomologyChoice.oracle t ht
end

section
variable {I : Type} [Fintype I]
theorem joint_worst (d : I → ℝ) :
    ∃ a, rule a ∧ (∀ i, a i = 0 ∨ a i = 1) ∧
      mean a d = (∑ i, min (d i) 0) ∧ mean (fun i => 1-a i) d = (∑ i, max (d i) 0) ∧
      ∀ b, rule b → mean a d ≤ mean b d ∧
        mean (fun i => 1-b i) d ≤ mean (fun i => 1-a i) d :=
  HomologyChoice.joint_worst d
end

section
variable {I : Type} [Fintype I]
theorem completion (d : I → ℝ) (T F : ℝ) :
    (∀ b, rule b → 0 ≤ T + mean b d ∧ F + mean (fun i => 1-b i) d ≤ 0) ↔
    0 ≤ T + (∑ i, min (d i) 0) ∧ F + (∑ i, max (d i) 0) ≤ 0 :=
  HomologyChoice.completion d T F
end

section
variable {I : Type} [Fintype I]
theorem fraction_ratio (q F T : ℝ) (mass : 0 < F+T) :
    ffrac q F T ↔ F/(F+T) ≤ q :=
  HomologyChoice.fraction_ratio q F T mass
end

section
variable {I : Type} [Fintype I]
theorem fraction_cost (q : ℝ) (w F T : I → ℝ) :
    ffrac q (mean w F) (mean w T) ↔ mean w (fun i => (1-q)*F i - q*T i) ≤ 0 :=
  HomologyChoice.fraction_cost q w F T
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem rank_count (t : I → ℝ) (k : ℕ) :
    (univ.filter (fun i => HomologyChoice.rank t i ≤ k)).card ≤ k :=
  HomologyChoice.rank_count t k
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem monte_carlo (p : X → ℝ) (hp : law p) (t : X → I → ℝ) (i : I) (k : ℕ)
    (exch : ∀ j, mean p (indicator (fun x => HomologyChoice.rank (t x) j ≤ k)) =
      mean p (indicator (fun x => HomologyChoice.rank (t x) i ≤ k))) :
    (Fintype.card I : ℝ) * mean p (indicator (fun x => HomologyChoice.rank (t x) i ≤ k))
      ≤ k :=
  HomologyChoice.monte_carlo p hp t i k exch
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
theorem per_query (p : X → ℝ) (hp : law p) (t : Y → X → I → ℝ) (i : I) (k : ℕ)
    (exch : ∀ y j, mean p (indicator (fun x => HomologyChoice.rank (t y x) j ≤ k)) =
      mean p (indicator (fun x => HomologyChoice.rank (t y x) i ≤ k))) :
    (Fintype.card I : ℝ) * mean p (fun x => ∑ y,
        indicator (fun z => HomologyChoice.rank (t y z) i ≤ k) x) ≤
      (Fintype.card Y : ℝ) * k :=
  HomologyChoice.per_query p hp t i k exch
end

section
theorem errors_per_query (F N : ℝ) (hn : 0 < N) :
    F/N ≤ 1/100 ↔ 100*F ≤ N :=
  HomologyChoice.errors_per_query F N hn
end

section
theorem classified (F T : ℝ) (ht : 0 < F+T) :
    F/(F+T) ≤ 1/10 ↔ 9*F ≤ T :=
  HomologyChoice.classified F T ht
end

section
theorem pairwise : (184:ℝ)/1000 > 179/1000 ∧ (179:ℝ)/1000 > 175/1000 ∧
    (175:ℝ)/1000 > 148/1000 ∧ (184:ℝ)/1000 - 105/1000 = 79/1000 ∧
    (105:ℝ)/1000 > 40/1000 :=
  HomologyChoice.pairwise
end

section
theorem profile : (488:ℝ)/1000 > 467/1000 ∧ (467:ℝ)/1000 > 442/1000 ∧
    (442:ℝ)/1000 > 340/1000 ∧ (340:ℝ)/1000 > 187/1000 ∧ (187:ℝ)/1000 > 177/1000 ∧
    (177:ℝ)/1000 > 22/1000 ∧ (442:ℝ)/1000 - 187/1000 = 255/1000 :=
  HomologyChoice.profile
end

section
theorem architecture : (9236:ℝ)/10000 - 9226/10000 = 10/10000 ∧
    (8999:ℝ)/10000 - 9031/10000 = -32/10000 ∧
    (9100:ℝ)/10000 - 9032/10000 = 68/10000 :=
  HomologyChoice.architecture
end

section
theorem denominator_reversal :
    (1:ℝ)/100 < 2/100 ∧ (1:ℝ)/(1+1) > 2/(2+20) ∧
    (1:ℝ)/100 ≤ 1/100 ∧ ¬(2:ℝ)/100 ≤ 1/100 ∧
    ¬(1:ℝ)/(1+1) ≤ 1/10 ∧ (2:ℝ)/(2+20) ≤ 1/10 :=
  HomologyChoice.denominator_reversal
end

section
theorem blast_coverage :
    rounded (chord (1/100) (47680344999999997/5000000000000000000) (17184449700000001/100000000000000000) (10343863/1000000000) (44172561/250000000)) 174627 ∧
    rounded (chord (1) (17253406200000001/20000000000000000) (13700227000000001/25000000000000000) (10395368410000001/10000000000000000) (56035722399999999/100000000000000000)) 557597 ∧
    rounded (chord (10) (45583353234999997/5000000000000000) (16403634924999999/25000000000000000) (13374221179999999/1000000000000000) (16651432499999999/25000000000000000)) 658202 :=
  HomologyChoice.blast_coverage
end

section
theorem blast_deficit :
    rounded ((23587549999999999/50000000000000000) - chord (109403/1000000) (5179863/50000000) (18247227499999999/50000000000000000) (111954417/1000000000) (37217536200000001/100000000000000000)) 101783 ∧
    rounded ((234903/500000) - chord (13913200000000001/100000000000000000) (13121621/100000000) (38731844100000001/100000000000000000) (14251186499999999/100000000000000000) (39521224199999999/100000000000000000)) 76956 :=
  HomologyChoice.blast_deficit
end

section
theorem very_coverage :
    rounded (chord (1/100) (24066999999999999/2500000000000000000) (60377/250000) (10554600000000001/1000000000000000000) (24959000000000001/100000000000000000)) 244759 ∧
    rounded (chord (1) (75738300000000003/100000000000000000) (11608099999999999/20000000000000000) (25371/25000) (58835999999999999/100000000000000000)) 587901 ∧
    rounded (chord (10) (70152099999999997/10000000000000000) (12439340000000001/20000000000000000) (21319/2000) (31315799999999999/50000000000000000)) 625529 :=
  HomologyChoice.very_coverage
end

section
theorem very_deficit :
    rounded ((18312411675000001/25000000000000000) - chord (67225772259999997/100000000000000) (49399149999999999/500000000000000) (64007400000000003/100000000000000000) (49399149999999999/500000000000000) (64007400000000003/100000000000000000)) 92422 ∧
    rounded ((13597999999999999/20000000000000000) - chord (16823099999999999/100000000000000) (49399149999999999/500000000000000) (64007400000000003/100000000000000000) (49399149999999999/500000000000000) (64007400000000003/100000000000000000)) 39826 :=
  HomologyChoice.very_deficit
end

section
theorem ultra_coverage :
    rounded (chord (1/100) (19257119999999999/2000000000000000000) (117061/500000) (10093899999999999/1000000000000000000) (23793/100000)) 237162 ∧
    rounded (chord (1) (82757199999999997/100000000000000000) (11868160000000001/20000000000000000) (107389/100000) (60325499999999999/100000000000000000)) 600301 ∧
    rounded (chord (10) (17220850000000001/2500000000000000) (32418849999999999/50000000000000000) (10761100000000001/1000000000000000) (16383824999999999/25000000000000000)) 653982 :=
  HomologyChoice.ultra_coverage
end

section
theorem ultra_deficit :
    rounded ((18312411675000001/25000000000000000) - chord (67225772259999997/100000000000000) (16823099999999999/100000000000000) (13597999999999999/20000000000000000) (16823099999999999/100000000000000) (13597999999999999/20000000000000000)) 52596 ∧
    rounded ((22227150000000001/50000000000000000) - chord (16500200000000001/200000000000000000) (79729300000000003/1000000000000000000) (20714750000000001/50000000000000000) (86971300000000001/1000000000000000000) (21151600000000001/50000000000000000)) 26904 :=
  HomologyChoice.ultra_deficit
end

end HomologyChoiceChallenge
