module
public import QuartetApprox.Paper
public section

namespace QuartetApproxChallenge
open QuartetApprox

theorem quartet_witness (t u : Fin 15) (different : split t ≠ split u) :
    ∃ j : Fin 4, omitted t j ≠ omitted u j := by
  exact QuartetApprox.quartet_witness t u different

theorem cover_bound {A B} [DecidableEq A] [DecidableEq B]
    (left : Finset A) (right : Finset B) (members : B → Finset A) (d : ℕ)
    (cover : left ⊆ right.biUnion members) (deg : ∀ j∈right,(members j).card≤d) :
    left.card ≤ right.card*d := by
  exact QuartetApprox.cover_bound left right members d cover deg

theorem low_anchor {A} [DecidableEq A] (anchors : Finset A) (ne : anchors.Nonempty)
    (err : A → ℕ) (k : ℕ) (incidence : ∑ a∈anchors,err a = 4*k) :
    ∃ a∈anchors, anchors.card*err a≤4*k := by
  exact QuartetApprox.low_anchor anchors ne err k incidence

theorem transfer (n k e B f : ℚ) (hn : 4≤n) (hf : 1≤f)
    (anchor : n*e ≤ 4*k) (lifted : B≤k+(n-3)*(1+f)*e) :
    n*B ≤ (n+4*(n-3)*(1+f))*k := by
  exact QuartetApprox.transfer n k e B f hn hf anchor lifted

theorem edge_interval (l p q r w : ℕ) (lp : l≤p) (pq : p≤q) (qr : q≤r)
    (left : p-l ≤ 2*w) (right : r-q ≤ 2*w) :
    ((Finset.Ico l r) \ (Finset.Ico p q)).card ≤ 4*w := by
  exact QuartetApprox.edge_interval l p q r w lp pq qr left right

theorem pair_samples (b q : ℕ) (i j : Fin b) (diff : i≠j) (x y : Fin q) :
    (Finset.univ.filter (fun f : Fin b → Fin q => f i=x ∧ f j=y)).card =
      q^(b-2) := by
  exact QuartetApprox.pair_samples b q i j diff x y

theorem repair_sample {A} [DecidableEq A] (samples : Finset A) (ne : samples.Nonempty)
    (bad : A → ℕ) (k m b q : ℕ)
    (half : m≤2*b*q)
    (witnessed : q^2 * (∑ a∈samples,bad a) ≤ samples.card*3*k) :
    ∃ a∈samples, m^2*bad a≤12*b^2*k := by
  exact QuartetApprox.repair_sample samples ne bad k m b q half witnessed

theorem substitution {α β} (f : β → Fragment) (g : α → QuartetApprox.Tree β) (t : QuartetApprox.Tree α) :
    summarize f (substitute g t) = summarize (summarize f ∘ g) t := by
  exact QuartetApprox.substitution f g t

theorem edge_stability {α β} (a : QuartetApprox.Tree α) (b : QuartetApprox.Tree β) (f : α → Fragment) (g : β → Fragment)
    (same : (pieces f a).Perm (pieces g b)) (few : (pieces f a).length≤2) :
    summarize f a = summarize g b := by
  exact QuartetApprox.edge_stability a b f g same few

theorem chain_charge {A B} [DecidableEq A] [DecidableEq B]
    (nodes : Finset A) (errors : Finset B) (weight : B → ℕ) (cost : A → ℕ)
    (visits : B → Finset A) (d : ℕ)
    (per : ∀ v∈nodes, cost v ≤ ∑ t∈errors, if v∈visits t then weight t else 0)
    (depth : ∀ t∈errors,(visits t).card≤d) :
    ∑ v∈nodes,cost v ≤ d * ∑ t∈errors,weight t := by
  exact QuartetApprox.chain_charge nodes errors weight cost visits d per depth

theorem local_sum {A} (edges : Finset A) (alg opt : A → ℕ) (fixed f : ℕ) (hf : 1≤f)
    (per : ∀ e∈edges, alg e ≤ f*opt e) :
    fixed + ∑ e∈edges,alg e ≤ f*(fixed+∑ e∈edges,opt e) := by
  exact QuartetApprox.local_sum edges alg opt fixed f hf per

theorem literal_factor (n : ℚ) (hn : 7≤n) :
    n+4*(n-3)*(1+(n-1)/6)≤n^2 := by
  exact QuartetApprox.literal_factor n hn

theorem anchored_approx (f : Nat → ℚ) (hf : ∀ n,1≤f n) (rooted : polyApprox 3 f) :
    polyApprox 4 (fun n => if n<4 then 1 else
      1+4*((n:ℚ)-3)*(1+f (n-1))/n) := by
  exact QuartetApprox.anchored_approx f hf rooted

theorem good_backbone (m b : Nat) (hb : 2≤b) (hm : 2*b≤ m) (t : QuartetApprox.Tree Nat)
    (valid : onLabels m t) (data : Profile) :
    ∃ A ⊆ Finset.range m, A.card=b ∧ ∃ B : QuartetApprox.Tree Nat,
      prune (fun x => decide (x∈A)) t=some B ∧
      (∀ e∈edgeNames B, ((Finset.range m \ A).filter (fun x => truePlace A x t=e)).card
        ≤ 4*((m+b-1)/b)) ∧
      m^2*((Finset.range m \ A).filter (fun x => predict data B x ≠ truePlace A x t)).card
        ≤ 12*b^2*score 3 m data t := by
  exact QuartetApprox.good_backbone m b hb hm t valid data

theorem weighted_decomposition (B : QuartetApprox.Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (unique : (labels B).Nodup) (apart : Disjoint extra (clade B))
    (inEdges : ∀ x∈extra, loc x∈edgeNames B) (requests : List (Request Nat))
    (proper : ∀ r∈requests, [r.close₁,r.close₂,r.far].Nodup ∧
      ∀ x∈[r.close₁,r.close₂,r.far], x∈extra∪clade B) :
    ∃ (C : Nat) (objective : Finset Nat → List (Request (Option Nat))),
      ∀ U : Finset Nat → QuartetApprox.Tree (Option Nat),
      (∀ e∈edgeNames B,(labels (U e)).Perm
        (none::((extra.filter (fun x => loc x=e)).toList.map some))) →
      tripleLoss (install U B) requests =
        C + ((edgeNames B).map (fun e => tripleLoss (U e) (objective e))).sum := by
  exact QuartetApprox.weighted_decomposition B extra loc unique apart inEdges requests proper

theorem dense_rooted (ε : ℚ) (pos : 0<ε) :
    polyApprox 3 (fun m => max 1 (ε*m)) := by
  exact QuartetApprox.dense_rooted ε pos

theorem quartet_linear (c : ℚ) (pos : 0<c) :
    polyApprox 4 (fun n => max 1 (c*n)) := by
  exact QuartetApprox.quartet_linear c pos

end QuartetApproxChallenge
