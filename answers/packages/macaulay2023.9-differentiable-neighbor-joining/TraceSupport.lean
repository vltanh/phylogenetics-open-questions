module
public import HardTrace

@[expose] public noncomputable section
namespace NeighborGradient
open DecoderFibres.NJ Finset

private theorem mem_pair {p : Pair} {live : List ℕ} :
    p∈pairs live ↔ p.1∈live ∧ p.2∈live ∧ p.1<p.2 := by
  rcases p with ⟨a,b⟩
  simp [pairs]

private theorem next_wf {live : List ℕ} {p : Pair} {u : ℕ} (nd : live.Nodup)
    (fresh : ∀ i∈live,i<u) (hp : p∈pairs live) :
    (next live p u).Nodup ∧ (∀ i∈next live p u,i<u+1) ∧
    (next live p u).length+1=live.length := by
  obtain ⟨a,b,lt⟩ := mem_pair.mp hp
  have nu : u∉live := fun h=>(Nat.lt_irrefl u) (fresh u h)
  have eq : live.filter (fun i=>i != p.1 && i != p.2) = (live.erase p.1).erase p.2 := by
    rw [(nd.erase _).erase_eq_filter,nd.erase_eq_filter,List.filter_filter]
    simp [Bool.and_comm]
  have b' : p.2∈live.erase p.1 := (List.mem_erase_of_ne (Nat.ne_of_gt lt)).mpr b
  simp only [next,eq,List.nodup_cons,List.mem_cons,List.length_cons]
  refine ⟨⟨fun h=>nu (List.mem_of_mem_erase (List.mem_of_mem_erase h)),(nd.erase _).erase _⟩,?_,?_⟩
  · intro i hi
    rcases hi with rfl|hi
    · omega
    · have := fresh i (List.mem_of_mem_erase (List.mem_of_mem_erase hi)); omega
  · rw [List.length_erase_of_mem b',List.length_erase_of_mem a]
    have len := List.length_pos_of_mem b'
    rw [List.length_erase_of_mem a] at len
    omega

private theorem candidates_nonempty {live : List ℕ} (nd : live.Nodup) (many:4≤live.length) :
    (pairs live).toFinset.Nonempty := by
  match live with
  | a::b::xs =>
    have ab : a≠b := fun e=>(List.nodup_cons.mp nd).1 (by simp [e])
    have al : a∈a::b::xs := by simp
    have bl : b∈a::b::xs := by simp
    rcases lt_or_gt_of_ne ab with small|big
    · exact ⟨(a,b),List.mem_toFinset.mpr (mem_pair.mpr ⟨al,bl,small⟩)⟩
    · exact ⟨(b,a),List.mem_toFinset.mpr (mem_pair.mpr ⟨bl,al,big⟩)⟩

/-- Every sampled terminal history satisfies the original decoder's Legal relation. -/
theorem walk_legal (β : ℝ) (k : ℕ) (past : List Pair) (live : List ℕ) (u : ℕ) (d : Table ℝ)
    (nd : live.Nodup) (fresh : ∀ i∈live,i<u) (size : live.length=k+3)
    (reward : List Pair→ℝ) (c : ℝ)
    (fixed : ∀ tr, Legal tr live u → reward (past.reverse++tr)=c) :
    walk β reward k past live u d =c := by
  induction k generalizing past live u d with
  | zero => simpa only [walk,List.append_nil] using fixed [] (show live.length=3 by omega)
  | succ k ih =>
    have h := candidates_nonempty nd (by omega)
    simp only [walk,ite_eq_left h]
    have eq (p) (hp:p∈(pairs live).toFinset) :
        walk β reward k (p::past) (next live p u) (u+1) (reduce d p u)=c := by
      have pr := List.mem_toFinset.mp hp
      obtain ⟨nd',fr',sz⟩ := next_wf nd fresh pr
      apply ih _ _ _ _ nd' fr' (by omega)
      intro tr leg
      have joined : Legal (p::tr) live u := ⟨by omega,pr,fun hu=>(Nat.lt_irrefl _) (fresh u hu),leg⟩
      simpa using fixed (p::tr) joined
    unfold mix
    rw [sum_congr rfl (g:=fun i=>boltz β (score live d i)*c) (fun i hi=>congrArg (boltz β (score live d i)*·) (eq i hi)),←sum_mul]
    change normalizer _ _ _*c/normalizer _ _ _ = _
    field_simp [(norm_pos _ h β (score live d)).ne']

theorem walk_nonneg (β : ℝ) (reward : List Pair→ℝ) (h : ∀ t,0≤reward t) (k rev live u d) :
    0≤walk β reward k rev live u d := by
  induction k generalizing rev live u d with
  | zero => exact h _
  | succ k ih =>
    simp only [walk]
    split_ifs with hs
    · rw [mix_eq]; exact sum_nonneg (fun i _=>mul_nonneg (prob_pos _ hs _ _ _).le (ih _ _ _ _))
    · exact h _

/-- Full support on ordinary trace-space, starting from a fresh integer above
all active cluster labels. -/
theorem legal_positive (β : ℝ) (tr past : List Pair) (live : List ℕ) (u : ℕ) (d : Table ℝ)
    (leg : Legal tr live u) (reward : List Pair→ℝ) (nonneg : ∀ t,0≤reward t)
    (pos : 0<reward (past.reverse++tr)) :
    0<walk β reward tr.length past live u d := by
  induction tr generalizing past live u d with
  | nil => simpa [walk] using pos
  | cons p tr ih =>
    obtain ⟨_,member,_,rest⟩ := leg
    have mem : p∈(pairs live).toFinset := List.mem_toFinset.mpr member
    have h : (pairs live).toFinset.Nonempty := ⟨_,mem⟩
    simp only [List.length_cons,walk,ite_eq_left h,mix_eq]
    apply sum_pos'
    · intro i _
      exact mul_nonneg (prob_pos _ h _ _ _).le (walk_nonneg β reward nonneg _ _ _ _ _)
    · exact ⟨p,mem,mul_pos (prob_pos _ h _ _ _) (ih _ _ _ _ rest (by simpa using pos))⟩

end NeighborGradient
