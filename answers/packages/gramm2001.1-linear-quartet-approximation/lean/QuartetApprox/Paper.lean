module
public import QuartetApprox.Models
public import QuartetApprox.Trees
public import QuartetApprox.Charging
public import QuartetApprox.MachineExact
public import QuartetApprox.Decomposition
public import QuartetApprox.Backbone
public import QuartetApprox.AnchorMachineApprox
public import QuartetApprox.RootedMachineApprox
public section
namespace QuartetApprox

/-- Paper theorem 1 (`th:transfer`), including a polynomial-time algorithm on complete inputs. -/
theorem anchored_approx (f : Nat → ℚ) (hf : ∀ n,1≤f n) (rooted : polyApprox 3 f) :
    polyApprox 4 (fun n => if n<4 then 1 else
      1+4*((n:ℚ)-3)*(1+f (n-1))/n) := by
  exact actual_anchored_approx f hf rooted

/-- Paper lemma 2 (`lem:sample`), stated on an actual labeled comparator tree, error profile
and the executable two-anchor prediction rule. -/
theorem good_backbone (m b : Nat) (hb : 2≤b) (hm : 2*b≤ m) (t : Tree Nat)
    (valid : onLabels m t) (data : Profile) :
    ∃ A ⊆ Finset.range m, A.card=b ∧ ∃ B : Tree Nat,
      prune (fun x => decide (x∈A)) t=some B ∧
      (∀ e∈edgeNames B, ((Finset.range m \ A).filter (fun x => truePlace A x t=e)).card
        ≤ 4*((m+b-1)/b)) ∧
      m^2*((Finset.range m \ A).filter (fun x => predict data B x ≠ truePlace A x t)).card
        ≤ 12*b^2*score 3 m data t := by
  -- Sample one actual leaf per consecutive DFS block, identify errors by their
  -- two-anchor query witnesses, and average over the finite product sample.
  exact actual_good_backbone m b hb hm t valid data

/-- Paper lemma 3 (`lem:local`), independence of the weighted losses in genuine decorated trees. -/
theorem weighted_decomposition (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (unique : (labels B).Nodup) (apart : Disjoint extra (clade B))
    (inEdges : ∀ x∈extra, loc x∈edgeNames B) (requests : List (Request Nat))
    (proper : ∀ r∈requests, [r.close₁,r.close₂,r.far].Nodup ∧
      ∀ x∈[r.close₁,r.close₂,r.far], x∈extra∪clade B) :
    ∃ (C : Nat) (objective : Finset Nat → List (Request (Option Nat))),
      ∀ U : Finset Nat → Tree (Option Nat),
      (∀ e∈edgeNames B,(labels (U e)).Perm
        (none::((extra.filter (fun x => loc x=e)).toList.map some))) →
      tripleLoss (install U B) requests =
        C + ((edgeNames B).map (fun e => tripleLoss (U e) (objective e))).sum := by
  -- Route each request by its unique owning group, retaining the marker for
  -- a queried lower leaf, and sum the independent weighted losses.
  exact actual_weighted_decomposition B extra loc unique apart inEdges requests

/-- Paper theorem 4 (`th:root`), all fixed positive linear coefficients in the rooted problem. -/
theorem dense_rooted (ε : ℚ) (pos : 0<ε) :
    polyApprox 3 (fun m => max 1 (ε*m)) := by
  exact actual_dense_rooted ε pos

/-- Paper theorem 5 (`th:main`), with a deterministic uniform machine for each coefficient. -/
theorem quartet_linear (c : ℚ) (pos : 0<c) :
    polyApprox 4 (fun n => max 1 (c*n)) := by
  -- Follow the paper's anchored transfer with ε=c/8 and exact finite exceptions.
  let ε : ℚ := c/8
  have hε : 0<ε := by dsimp [ε]; positivity
  let f : Nat → ℚ := fun m => max 1 (ε*m)
  have hroot : polyApprox 3 f := dense_rooted ε hε
  have hquad := anchored_approx f (fun _ => le_max_left _ _) hroot
  obtain ⟨K, hK⟩ := exists_nat_gt (40/c)
  apply polyApprox_eventually_mono 4 _ _ (fun _ => le_max_left _ _) (max 4 K) _ hquad
  intro n hn
  have hn4 : 4≤n := (le_max_left 4 K).trans hn
  have hnK : K≤n := (le_max_right 4 K).trans hn
  have hx : (4:ℚ)≤n := by exact_mod_cast hn4
  have hxpos : (0:ℚ)<n := by linarith
  have hc : (40:ℚ)<c*n := by
    have hdiv : 40/c<(n:ℚ) := hK.trans_le (by exact_mod_cast hnK)
    simpa [mul_comm] using (div_lt_iff₀ pos).mp hdiv
  have hcast : ((n-1:Nat):ℚ)=(n:ℚ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlarge : (1:ℚ)≤ε*((n-1:Nat):ℚ) := by
    rw [hcast]
    dsimp [ε]
    nlinarith [mul_nonneg pos.le (show (0:ℚ)≤(n:ℚ)-4 by linarith)]
  simp only [ite_eq_right (show ¬n<4 by omega), f, max_eq_right hlarge]
  apply le_trans _ (le_max_right _ _)
  rw [hcast]
  have hr : 1+4*((n:ℚ)-3)*(1+ε*((n:ℚ)-1))/(n:ℚ) ≤
      1+4*(1+ε*((n:ℚ)-1)) := by
    refine add_le_add (le_refl (1:ℚ)) ?_
    apply (div_le_iff₀ hxpos).mpr
    dsimp [ε]
    nlinarith [mul_nonneg pos.le (show (0:ℚ)≤(n:ℚ)-1 by linarith)]
  apply hr.trans
  dsimp [ε]
  nlinarith


end QuartetApprox
