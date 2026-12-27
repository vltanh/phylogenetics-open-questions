import LeastSymmetry.Compression

/-! Actual unordered tree grammar, structurally recursive in a height budget.
The published Colless split theorem is the credited bridge to globally
minimum-Colless trees. The new symmetry optimization is proved below. -/
namespace LeastSymmetry
open Finset

def collessMin : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n+2 => collessMin ((n+2)/2) + collessMin ((n+3)/2) + (n+2)%2
termination_by n => n
decreasing_by all_goals omega

def StrictSplit (n : ℕ) :=
  {a : Fin n // 0<a.val ∧ a.val<n-a.val ∧
    collessMin a.val + collessMin (n-a.val) + ((n-a.val)-a.val) = collessMin n}

def EqualWitness (n : ℕ) := PLift (2≤n ∧ n%2=0)

instance finiteStrictSplit (n : ℕ) : Finite (StrictSplit n) := by
  unfold StrictSplit
  infer_instance

instance finiteEqualWitness (n : ℕ) : Finite (EqualWitness n) := by
  unfold EqualWitness
  infer_instance

noncomputable instance strictSplitFintype (n : ℕ) : Fintype (StrictSplit n) :=
  Fintype.ofFinite _

noncomputable instance equalWitnessFintype (n : ℕ) : Fintype (EqualWitness n) :=
  Fintype.ofFinite _

/-- Each genuine unordered shape with height at most h occurs once. The
height parameter makes the tree type structurally recursive. A leaf is present
only at n=1; unequal child sizes determine their order; equal sizes use Sym2. -/
def OptimalShape (h n : ℕ) : Type :=
  Nat.rec (motive := fun _ => ℕ → Type)
    (fun k => PLift (k = 1))
    (fun _ shapes k => PLift (k = 1) ⊕
      ((Σ a : StrictSplit k, shapes a.val.val × shapes (k - a.val.val)) ⊕
        (EqualWitness k × Sym2 (shapes (k / 2))))) h n

instance finiteOptimalShape (h n : ℕ) : Finite (OptimalShape h n) := by
  induction h generalizing n with
  | zero => exact inferInstanceAs (Finite (PLift (n = 1)))
  | succ h ih =>
    letI (k : ℕ) : Finite (OptimalShape h k) := ih k
    letI : Finite (Sym2 (OptimalShape h (n/2))) := by
      classical
      letI := Fintype.ofFinite (OptimalShape h (n/2))
      infer_instance
    change Finite (PLift (n = 1) ⊕
      ((Σ a : StrictSplit n, OptimalShape h a.val.val × OptimalShape h (n - a.val.val)) ⊕
        (EqualWitness n × Sym2 (OptimalShape h (n / 2)))))
    infer_instance

noncomputable instance optimalShapeFintype (h n : ℕ) : Fintype (OptimalShape h n) :=
  Fintype.ofFinite _
noncomputable instance optimalShapeDecidableEq (h n : ℕ) : DecidableEq (OptimalShape h n) :=
  Classical.decEq _

noncomputable def symmetry : (h n : ℕ) → OptimalShape h n → ℕ
  | 0, _, _ => 0
  | h+1, _, .inl _ => 0
  | h+1, n, .inr (.inl ⟨a,x,y⟩) => symmetry h a.val.val x + symmetry h (n-a.val.val) y
  | h+1, n, .inr (.inr (_,q)) => pairScore (symmetry h (n/2)) q

def leafRoot (h n : ℕ) (p : PLift (n=1)) : OptimalShape (h+1) n := .inl p

def strictRoot (h n : ℕ) (a : StrictSplit n)
    (p : OptimalShape h a.val.val × OptimalShape h (n-a.val.val)) : OptimalShape (h+1) n :=
  .inr (.inl ⟨a,p⟩)
def equalRoot (h n : ℕ) (ev : EqualWitness n)
    (q : Sym2 (OptimalShape h (n/2))) : OptimalShape (h+1) n := .inr (.inr (ev,q))

theorem strictRoot_injective (h n : ℕ) (a : StrictSplit n) :
    Function.Injective (strictRoot h n a) := by
  intro x y he
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj he))).2

theorem equalRoot_injective (h n : ℕ) (ev : EqualWitness n) :
    Function.Injective (equalRoot h n ev) := by
  intro x y he
  exact congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj he))

/-- Candidate expansion from supplied actual child-shape families. -/
noncomputable def candidates (h n : ℕ) (A : (k : ℕ) → Finset (OptimalShape h k)) :
    Finset (OptimalShape (h+1) n) := by
  classical
  exact ((Finset.univ : Finset (PLift (n=1))).image (leafRoot h n)) ∪
    ((Finset.univ.biUnion fun a : StrictSplit n =>
      ((A a.val.val) ×ˢ (A (n-a.val.val))).image (strictRoot h n a)) ∪
     (Finset.univ.biUnion fun ev : EqualWitness n =>
      ((A (n/2)).sym2).image (equalRoot h n ev)))

/-- Structurally recursive exact optimizer; the height budget is a proof
index. At h≥n−1 it includes every n-leaf rooted binary tree. -/
noncomputable def compressed : (h n : ℕ) → Finset (OptimalShape h n)
  | 0, _ => Finset.univ
  | h+1, n => takeLeast (symmetry (h+1) n) 3 (candidates h n (compressed h))

theorem candidate_coverage (h n : ℕ) (A : (k : ℕ) → Finset (OptimalShape h k))
    (ih : ∀ k, Covers (symmetry h k) Finset.univ (A k)) :
    Covers (symmetry (h+1) n) Finset.univ (candidates h n A) := by
  classical
  refine ⟨Finset.subset_univ _, ?_⟩
  intro t _ hn
  rcases t with p | (⟨a,x,y⟩ | ⟨ev,q⟩)
  · apply False.elim
    apply hn
    unfold candidates
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩
  · have hp := covers_product (symmetry h a.val.val) (symmetry h (n-a.val.val))
      Finset.univ (A a.val.val) Finset.univ (A (n-a.val.val)) (ih _) (ih _)
    have himg := covers_image _ (symmetry (h+1) n) (strictRoot h n a)
      (strictRoot_injective h n a) (fun _ => rfl) _ _ hp
    have hmem : strictRoot h n a (x,y) ∈
        (Finset.univ ×ˢ Finset.univ).image (strictRoot h n a) := by simp
    have hsubset : ((A a.val.val) ×ˢ (A (n-a.val.val))).image (strictRoot h n a) ⊆
        candidates h n A := by
      intro z hz
      unfold candidates
      apply Finset.mem_union_right
      apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hz⟩
    have hnot : strictRoot h n a (x,y) ∉
        ((A a.val.val) ×ˢ (A (n-a.val.val))).image (strictRoot h n a) :=
      fun hz => hn (hsubset hz)
    obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw,hut,hvt,hwt⟩ := himg.2 _ hmem hnot
    exact ⟨u,v,w,hsubset hu,hsubset hv,hsubset hw,huv,huw,hvw,hut,hvt,hwt⟩
  · change Sym2 (OptimalShape h (n/2)) at q
    have hp := covers_square (symmetry h (n/2)) Finset.univ (A (n/2)) (ih _)
    have himg := covers_image _ (symmetry (h+1) n) (equalRoot h n ev)
      (equalRoot_injective h n ev) (fun _ => rfl) _ _ hp
    have hmem : equalRoot h n ev q ∈ Finset.univ.sym2.image (equalRoot h n ev) := by
      refine Finset.mem_image.mpr ⟨q, ?_, rfl⟩
      induction q using Sym2.ind with | _ a b =>
        exact Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩
    have hsubset : (A (n/2)).sym2.image (equalRoot h n ev) ⊆ candidates h n A := by
      intro z hz
      unfold candidates
      apply Finset.mem_union_right
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨ev,Finset.mem_univ _,hz⟩
    have hnot : equalRoot h n ev q ∉ (A (n/2)).sym2.image (equalRoot h n ev) :=
      fun hz => hn (hsubset hz)
    obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw,hut,hvt,hwt⟩ := himg.2 _ hmem hnot
    exact ⟨u,v,w,hsubset hu,hsubset hv,hsubset hw,huv,huw,hvw,hut,hvt,hwt⟩

/-- All-size correctness, instantiated on actual unordered tree shapes. -/
theorem compressed_covers (h n : ℕ) :
    Covers (symmetry h n) Finset.univ (compressed h n) := by
  classical
  induction h generalizing n with
  | zero =>
    constructor
    · simp [compressed]
    · intro t _ hn; exact (hn (by simp [compressed])).elim
  | succ h ih =>
    rw [compressed]
    exact covers_trans _ _ _ _ (candidate_coverage h n (compressed h) ih) (takeThree_covers _ _)

theorem compressed_optimum (h n m : ℕ) :
    (∀ t : OptimalShape h n, m ≤ symmetry h n t) ↔
      ∀ t∈compressed h n, m ≤ symmetry h n t := by
  simpa only [Finset.mem_univ,true_implies] using
    covers_minimum (symmetry h n) Finset.univ (compressed h n) (compressed_covers h n) m

theorem compressed_attainment (h n m : ℕ)
    (hlo : ∀ t : OptimalShape h n, m ≤ symmetry h n t) :
    (∃ t : OptimalShape h n, symmetry h n t=m) ↔
      ∃ t∈compressed h n, symmetry h n t=m := by
  simpa only [Finset.mem_univ,true_and] using
    covers_attainment (symmetry h n) Finset.univ (compressed h n) (compressed_covers h n) m
      (fun t _ => hlo t)

theorem compressed_card (h n : ℕ) : (compressed h n).card≤3 := by
  cases h with
  | zero =>
    letI : Subsingleton (OptimalShape 0 n) := inferInstanceAs (Subsingleton (PLift (n = 1)))
    have hc : (compressed 0 n).card≤1 := Finset.card_le_one.mpr
      (fun a _ b _ => Subsingleton.elim a b)
    omega
  | succ h => rw [compressed]; exact takeLeast_card _ _ _

/-- Elementary full-binary-tree budget bound, formalized independently of
the Colless characterization. Thus h=n−1 loses no n-leaf shapes. -/
inductive RawTree where
  | leaf : RawTree
  | fork : RawTree → RawTree → RawTree

def rawLeaves : RawTree → ℕ
  | .leaf => 1
  | .fork a b => rawLeaves a+rawLeaves b

def rawHeight : RawTree → ℕ
  | .leaf => 0
  | .fork a b => max (rawHeight a) (rawHeight b)+1

theorem rawLeaves_pos (t : RawTree) : 0<rawLeaves t := by
  induction t with
  | leaf => decide
  | fork a b ha hb => simp only [rawLeaves]; omega

theorem raw_height_budget (t : RawTree) : rawHeight t≤rawLeaves t-1 := by
  induction t with
  | leaf => decide
  | fork a b ha hb =>
    have pa := rawLeaves_pos a
    have pb := rawLeaves_pos b
    simp only [rawHeight,rawLeaves]
    rcases le_total (rawHeight a) (rawHeight b) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega

end LeastSymmetry
