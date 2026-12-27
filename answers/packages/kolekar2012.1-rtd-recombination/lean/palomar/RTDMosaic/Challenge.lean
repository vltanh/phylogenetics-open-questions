import Mathlib

namespace RTDMosaic

abbrev Base := Fin 4

namespace Base
@[simp] def A : Base := 0
@[simp] def C : Base := 1
@[simp] def G : Base := 2
@[simp] def T : Base := 3
end Base

abbrev DNA := List Base

def «prefix» : DNA → DNA → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => decide (a = b) && «prefix» u v

def literalStarts (s w : DNA) : List ℕ :=
  (List.range s.length).filter fun p => «prefix» w (s.drop p)

def greedyFrom (k ready : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => if ready ≤ p then p :: greedyFrom k (p + k) ps
    else greedyFrom k ready ps

def returnGaps (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | p :: q :: ps => (q - (p + k)) :: returnGaps k (q :: ps)

def literalReturns (s w : DNA) : List ℕ :=
  if w = [] then [] else
    returnGaps w.length (greedyFrom w.length 0 (literalStarts s w))

def returnHistogram (s w : DNA) : Multiset ℕ := (literalReturns s w : Multiset ℕ)

abbrev Observation (K : ℕ) := (k : Fin (K + 1)) → (Fin k.val → Base) → Multiset ℕ

def observe (K : ℕ) (s : DNA) : Observation K :=
  fun _ w => returnHistogram s (List.ofFn w)

abbrev Moments := ℕ × ℕ × ℕ

namespace Moments
@[simp] def count (m : Moments) : ℕ := m.1
@[simp] def total (m : Moments) : ℕ := m.2.1
@[simp] def squares (m : Moments) : ℕ := m.2.2
end Moments

def moments (gaps : List ℕ) : Moments :=
  ⟨gaps.length, gaps.sum, (gaps.map fun x => x*x).sum⟩

def addGap (g : ℕ) (m : Moments) : Moments :=
  ⟨m.count + 1, m.total + g, m.squares + g*g⟩

def addMoments (a b : Moments) : Moments :=
  ⟨a.count + b.count, a.total + b.total, a.squares + b.squares⟩

def mean (m : Moments) : ℚ := (m.total : ℚ) / m.count

def variance (m : Moments) : ℚ := (m.squares : ℚ) / m.count - mean m ^ 2

def suffixSummary (k ready : ℕ) (ps : List ℕ) : Moments :=
  moments (returnGaps k (greedyFrom k ready ps))

def train (L : ℕ) (runs : List ℕ) : DNA :=
  List.replicate L Base.C ++ runs.flatMap
    (fun a => List.replicate a Base.A ++ List.replicate L Base.C)

def parentP : DNA := train 5 [5,5,6,5,6,5]
def parentQ : DNA := train 5 [5,6,5,6,5,5]
def mosaic : DNA := train 5 [5,5,6,6,5,5]

def window (s : DNA) (p k : ℕ) : DNA := (s.drop p).take k

def simpleWord (w : DNA) : Prop :=
  ∃ a b : ℕ, w = List.replicate a Base.A ++ List.replicate b Base.C ∨
    w = List.replicate a Base.C ++ List.replicate b Base.A

def offset (d : ℕ) (ps : List ℕ) : List ℕ := ps.map (d + ·)
def interval (b n : ℕ) : List ℕ := offset b (List.range n)

def progression (b q k : ℕ) : List ℕ := (List.range q).map (fun j => b+j*k)
def rawRun (n k : ℕ) : List ℕ := if k ≤ n then interval 0 (n-k+1) else []

def lastPos : List ℕ → ℕ
  | [] => 0
  | [p] => p
  | _ :: q :: ps => lastPos (q :: ps)

def formulaA (L k : ℕ) (as : List ℕ) : Multiset ℕ :=
  Multiset.replicate (as.map (fun a => a/k-1)).sum 0 +
    (as.dropLast.map (fun a => L+a%k) : Multiset ℕ)

def formulaC (L k : ℕ) (as : List ℕ) : Multiset ℕ :=
  Multiset.replicate ((as.length+1)*(L/k-1)) 0 +
    (as.map (fun a => a+L%k) : Multiset ℕ)

def formulaCA (L k : ℕ) (as : List ℕ) : Multiset ℕ :=
  (as.dropLast.map (fun a => a+L-k) : Multiset ℕ)

def formulaAC (L k : ℕ) (as : List ℕ) : Multiset ℕ :=
  (as.tail.map (fun a => a+L-k) : Multiset ℕ)

def SameRunData (as bs : List ℕ) : Prop :=
  (as : Multiset ℕ) = (bs : Multiset ℕ) ∧
  (as.tail : Multiset ℕ) = (bs.tail : Multiset ℕ) ∧
  (as.dropLast : Multiset ℕ) = (bs.dropLast : Multiset ℕ)

def ShortEqual (K : ℕ) (s t : DNA) : Prop :=
  ∀ w : DNA, w.length ≤ K → returnHistogram s w = returnHistogram t w

def pRuns (s t : ℕ) : List ℕ := [s,s,t,s,t,s]
def qRuns (s t : ℕ) : List ℕ := [s,t,s,t,s,s]
def rRuns (s t : ℕ) : List ℕ := [s,s,t,t,s,s]

def familyP (K : ℕ) : DNA := train K (pRuns K (K+1))
def familyQ (K : ℕ) : DNA := train K (qRuns K (K+1))
def familyR (K : ℕ) : DNA := train K (rRuns K (K+1))

def prefixP (K : ℕ) : DNA := train K [K,K,K+1]
def prefixQ (K : ℕ) : DNA := train K [K,K+1,K]
def suffixP (K : ℕ) : DNA := [K,K+1,K].flatMap
  (fun a => List.replicate a Base.A ++ List.replicate K Base.C)
def suffixQ (K : ℕ) : DNA := [K+1,K,K].flatMap
  (fun a => List.replicate a Base.A ++ List.replicate K Base.C)

end RTDMosaic

namespace RTDMosaicChallenge
open RTDMosaic

theorem window_train_cons (L a p k : ℕ) (as : List ℕ)
    (hL : k ≤ L) (ha : k ≤ a) :
    window (train L (a :: as)) p k =
      if p + k ≤ L then List.replicate k Base.C
      else if p < L then
        List.replicate (L-p) Base.C ++ List.replicate (k-(L-p)) Base.A
      else if p + k ≤ L+a then List.replicate k Base.A
      else if p < L+a then
        List.replicate (L+a-p) Base.A ++ List.replicate (k-(L+a-p)) Base.C
      else window (train L as) (p-(L+a)) k := by
  sorry

theorem histogram_a (L k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : ∀ a∈as,k ≤ a) :
    returnHistogram (train L as) (List.replicate k Base.A) = formulaA L k as := by
  sorry

theorem histogram_c (L k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : ∀ a∈as,k ≤ a) :
    returnHistogram (train L as) (List.replicate k Base.C) = formulaC L k as := by
  sorry

theorem histogram_ca (L u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : ∀ a∈as,u+v ≤ a) :
    returnHistogram (train L as) (List.replicate u Base.C ++ List.replicate v Base.A) =
      formulaCA L (u+v) as := by
  sorry

theorem histogram_ac (L u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : ∀ a∈as,u+v ≤ a) :
    returnHistogram (train L as) (List.replicate u Base.A ++ List.replicate v Base.C) =
      formulaAC L (u+v) as := by
  sorry

theorem histogram_other (L : ℕ) (as : List ℕ) (w : DNA)
    (hw : w ≠ []) (hL : w.length ≤ L) (ha : ∀ a∈as,w.length ≤ a)
    (hnot : ¬simpleWord w) : returnHistogram (train L as) w = 0 := by
  sorry

theorem short_profile_fibre (K L : ℕ) (as bs : List ℕ)
    (hK : 2 ≤ K) (hL : K ≤ L) (ha : ∀ a∈as,K ≤ a) (hb : ∀ b∈bs,K ≤ b) :
    ShortEqual K (train L as) (train L bs) ↔ SameRunData as bs := by
  sorry

theorem interior_permutation_data (first last : ℕ) (xs ys : List ℕ)
    (hp : xs.Perm ys) : SameRunData (first::(xs++[last])) (first::(ys++[last])) := by
  sorry

theorem arbitrary_bound_mosaic_profiles (K L s t : ℕ)
    (hL : K ≤ L) (hs : K ≤ s) (ht : K ≤ t) :
    ShortEqual K (train L (pRuns s t)) (train L (rRuns s t)) ∧
    ShortEqual K (train L (qRuns s t)) (train L (rRuns s t)) := by
  sorry

theorem family_lengths (K : ℕ) :
    (familyP K).length=13*K+2 ∧ (familyQ K).length=13*K+2 ∧
    (familyR K).length=13*K+2 ∧ (prefixP K).length=7*K+1 ∧
    (prefixQ K).length=7*K+1 := by
  sorry

theorem family_single_crossover (K : ℕ) :
    familyR K = (familyP K).take (7*K+1) ++ (familyQ K).drop (7*K+1) := by
  sorry

theorem family_novel (K : ℕ) (hK : 1 ≤ K) :
    familyR K ≠ familyP K ∧ familyR K ≠ familyQ K := by
  sorry

theorem family_profiles (K : ℕ) :
    observe K (familyP K) = observe K (familyR K) ∧
    observe K (familyQ K) = observe K (familyR K) := by
  sorry

theorem no_raw_parent_classifier (K : ℕ)
    (f : DNA → DNA → Observation K → Bool) :
    ¬(f (familyP K) (familyQ K) (observe K (familyP K)) = false ∧
      f (familyP K) (familyQ K) (observe K (familyR K)) = true) := by
  sorry

theorem family_randomized_error_sum (K : ℕ)
    (p : DNA → DNA → Observation K → ℝ) :
    p (familyP K) (familyQ K) (observe K (familyP K)) +
      (1-p (familyP K) (familyQ K) (observe K (familyR K))) = 1 := by
  sorry

theorem family_worst_error (K : ℕ)
    (p : DNA → DNA → Observation K → ℝ) :
    (1/2 : ℝ) ≤ max (p (familyP K) (familyQ K) (observe K (familyP K)))
      (1-p (familyP K) (familyQ K) (observe K (familyR K))) := by
  sorry

theorem equal_histograms_equal_moments (s t w : DNA)
    (h : returnHistogram s w = returnHistogram t w) :
    moments (literalReturns s w) = moments (literalReturns t w) := by
  sorry

theorem greedy_filter_lower (k lower ready : ℕ) (ps : List ℕ) :
    greedyFrom k ready (ps.filter fun p => lower ≤ p) =
      greedyFrom k (max lower ready) ps := by
  sorry

theorem suffix_recurrence (k p q : ℕ) (ps tail : List ℕ)
    (hnext : greedyFrom k (p + k) ps = q :: tail) :
    suffixSummary k 0 (p :: ps) =
      addGap (q - (p + k)) (moments (returnGaps k (q :: tail))) := by
  sorry

theorem suffix_terminal (k p : ℕ) (ps : List ℕ)
    (hnext : greedyFrom k (p + k) ps = []) :
    suffixSummary k 0 (p :: ps) = ⟨0,0,0⟩ := by
  sorry

theorem suffix_boundary_summary (k b : ℕ) (ps : List ℕ) :
    moments (returnGaps k (greedyFrom k 0 (ps.filter fun p => b ≤ p))) =
      suffixSummary k b ps := by
  sorry

theorem prefix_summary_extend (k p q : ℕ) (ps : List ℕ)
    (hq : lastPos (p::ps)+k ≤ q) :
    moments (returnGaps k ((p::ps) ++ [q])) =
      addGap (q-(lastPos (p::ps)+k)) (moments (returnGaps k (p::ps))) := by
  sorry

end RTDMosaicChallenge
