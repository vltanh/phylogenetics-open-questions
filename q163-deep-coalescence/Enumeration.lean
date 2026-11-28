import Spectrum

namespace HeightProfile

/-- Build profiles from the root down, respecting a common internal-node budget. -/
def nextWidths (N : Nat) (xs : List Nat) : List Nat :=
  ((List.range (min (xs.sum+1) (N-xs.sum) + 1)).filter
    (fun k => decide (0 < k ∧ xs.headD 0 ≤ k)))

def upTo (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | h+1 => [] :: (upTo N h).flatMap (fun xs => (nextWidths N xs).map (· :: xs))

theorem mem_upTo (N h : Nat) (xs : List Nat) : xs ∈ upTo N h ↔
    Admissible xs ∧ xs.sum ≤ N ∧ xs.length ≤ h := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [upTo,Admissible.empty]
    | cons k xs => simp [upTo]
  | succ h ih =>
    cases xs with
    | nil => simp [upTo,Admissible.empty]
    | cons k xs =>
      simp only [upTo,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,
        List.mem_map,List.cons.injEq,List.length_cons,List.sum_cons]
      constructor
      · rintro ⟨ys,hy,v,hv,rfl,rfl⟩
        obtain ⟨ha,hn,hl⟩ := (ih _).mp hy
        simp only [nextWidths,List.mem_filter,List.mem_range,decide_eq_true_eq] at hv
        exact ⟨.cons ha (by omega) (by omega) (by omega),by omega,by omega⟩
      · rintro ⟨ha,hn,hl⟩
        cases ha with
        | cons tail pos down slots =>
          refine ⟨xs,(ih _).mpr ⟨tail,by omega,by omega⟩,k,?_,rfl,rfl⟩
          simp only [nextWidths,List.mem_filter,List.mem_range,decide_eq_true_eq]; omega

theorem length_le_mass {xs : List Nat} (hx : Admissible xs) : xs.length ≤ xs.sum := by
  induction hx with
  | empty => decide
  | cons _ pos _ _ ih => simp only [List.length_cons,List.sum_cons]; omega

def rows (n : Nat) : List (List Nat) :=
  (upTo (n-1) (n-1)).filter (fun ks => decide (ks.sum+1=n))

theorem mem_rows {n : Nat} {ks : List Nat} : ks ∈ rows n ↔ Admissible ks ∧ ks.sum+1=n := by
  simp only [rows,List.mem_filter,decide_eq_true_eq,mem_upTo]
  constructor
  · rintro ⟨⟨ha,_,_⟩,hs⟩; exact ⟨ha,hs⟩
  · rintro ⟨ha,hs⟩
    have := length_le_mass ha
    exact ⟨⟨ha,by omega,by omega⟩,hs⟩

/-- All diameters for an exact leaf/cherry count. Different profiles may give duplicates. -/
def diameters (n c : Nat) : List Nat :=
  ((rows n).filter (fun ks => decide (ks.headD 0=c))).map (fun ks => triangle (n-1)-penalty ks)

theorem mem_diameters (n c d : Nat) : d ∈ diameters n c ↔
    (∃ g : BranchTree Nat, g.labels.Nodup ∧ g.size=n ∧ g.width 1=c ∧
      (∀ s, g.labels.Perm s.labels → BranchTree.dc g s ≤ d) ∧
      ∃ s, g.labels.Perm s.labels ∧ BranchTree.dc g s=d) := by
  rw [BranchTree.spectrum]
  simp only [diameters,List.mem_map,List.mem_filter,decide_eq_true_eq,mem_rows]
  constructor
  · rintro ⟨ks,⟨⟨ha,hn⟩,hc⟩,rfl⟩
    obtain ⟨g,hv,eq⟩ := (BranchTree.profile_realized _).mpr ha
    have hm := g.widths_mass
    obtain ⟨s,_,he⟩ := BranchTree.diameter_attained g hv
    rw [eq] at he hm
    have sz : g.size=n := by omega
    rw [sz] at he
    exact ⟨ks,ha,hn,hc,by omega⟩
  · rintro ⟨ks,ha,hn,hc,hd⟩
    exact ⟨ks,⟨⟨ha,hn⟩,hc⟩,by omega⟩

theorem twelve_four (d : Nat) :
    d ∈ diameters 12 4 ↔ d ∈ [42,43,45,46,47,48,49] := by
  have forward : (diameters 12 4).all
      (fun v => [42,43,45,46,47,48,49].contains v) = true := by decide +kernel
  have back : [42,43,45,46,47,48,49].all
      (fun v => (diameters 12 4).contains v) = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp forward _ h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp back _ h)⟩

/-- No two profiles before ten leaves reverse the proposed ordering. -/
theorem before_ten {n : Nat} (hn : n < 10) {a b : List Nat} (ha : a ∈ rows n)
    (hb : b ∈ rows n) (hc : b.headD 0 < a.headD 0) : penalty b ≤ penalty a := by
  have certificate : ∀ j : Fin 10, (rows j.val).all (fun x => (rows j.val).all
      (fun y => decide (y.headD 0 < x.headD 0 → penalty y ≤ penalty x))) = true := by
    decide +kernel
  have hx := List.all_eq_true.mp (certificate ⟨n,hn⟩) a ha
  have hy := List.all_eq_true.mp hx b hb
  exact (of_decide_eq_true hy) hc

end HeightProfile
