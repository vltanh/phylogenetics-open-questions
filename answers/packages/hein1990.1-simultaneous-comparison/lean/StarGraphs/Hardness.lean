module
public import StarGraphs.Blocks
public section
namespace StarGraphs

private theorem identityEdit (x : List Bool) : Edit x x 0 := by
  induction x with
  | nil => exact .nil
  | cons b x ih => simpa [mismatch] using Edit.pair b b ih

private theorem zero_eq {x y : List Bool} {n} (h : Edit x y n) (hn : n=0) : x=y := by
  induction h with
  | nil => rfl
  | skip => omega
  | insert => omega
  | @pair _ _ n c b _ ih =>
    by_cases h : c=b
    · subst b
      simp [mismatch] at hn
      rw [ih hn]
    · simp [mismatch,h] at hn

private theorem anyEdit (x y : List Bool) : ∃ n, Edit x y n := by
  induction x with
  | nil =>
    induction y with
    | nil => exact ⟨0,.nil⟩
    | cons b y ih => obtain ⟨n,h⟩ := ih; exact ⟨_,.skip b h⟩
  | cons b x ih => obtain ⟨n,h⟩ := ih; exact ⟨_,.insert b h⟩

/-- A deterministic two-state transition at each coordinate recognizes the clause. -/
theorem clause_graph (c : Clause) (s : Bool) (z : List Bool) (t : Bool) :
    ClauseRun c s z t ↔ z.length=c.length ∧ t=(s || holds c z) := by
  induction c generalizing s z t with
  | nil =>
    cases z with
    | nil => constructor <;> intro h
             · cases h; simp [holds]
             · obtain ⟨_,rfl⟩ := h; simpa [holds] using ClauseRun.nil s
    | cons => constructor <;> intro h
              · cases h
              · simp at h
  | cons a c ih =>
    cases z with
    | nil => constructor <;> intro h
             · cases h
             · simp at h
    | cons b z =>
      constructor
      · intro h
        cases h with
        | cons _ r =>
          obtain ⟨len,eq⟩ := (ih _ _ _).mp r
          simp [len,eq,step,holds,Bool.or_assoc]
      · rintro ⟨len,eq⟩
        apply ClauseRun.cons
        apply (ih _ _ _).mpr
        exact ⟨by simpa using len,by simpa [step,holds,Bool.or_assoc] using eq⟩

private theorem repair (c : Clause) (z : List Bool) (hc : nonemptyClause c)
    (len : z.length=c.length) (bad : holds c z=false) :
    ∃ x, accepted c x ∧ Edit z x 1 := by
  induction c generalizing z with
  | nil => simpa [nonemptyClause] using hc
  | cons a c ih =>
    cases z with
    | nil => simp at len
    | cons b z =>
      have tailLen : z.length=c.length := by simpa using len
      simp only [holds,Bool.or_eq_false_iff] at bad
      by_cases hit : ∃ h, a h=true
      · obtain ⟨h,hh⟩ := hit
        have ne : b ≠ h := by intro eq; subst h; simp [hh] at bad
        exact ⟨h::z,⟨by simp [tailLen],by simp [holds,hh]⟩,
          by simpa [mismatch,ne] using Edit.pair b h (identityEdit z)⟩
      · have tailClause : nonemptyClause c := by
          obtain ⟨lit,mem,b,h⟩ := hc
          rcases List.mem_cons.mp mem with rfl | here
          · exact False.elim (hit ⟨b,h⟩)
          · exact ⟨lit,here,b,h⟩
        obtain ⟨x,⟨lx,sat⟩,edit⟩ := ih z tailClause tailLen bad.2
        exact ⟨b::x,⟨by simp [lx],by simp [holds,sat]⟩,
          by simpa [mismatch] using Edit.pair b b edit⟩

private theorem satisfiable (c : Clause) (hc : nonemptyClause c) : ∃ x, accepted c x := by
  let z := List.replicate c.length false
  have len : z.length=c.length := by simp [z]
  cases good : holds c z with
  | true => exact ⟨z,len,good⟩
  | false => obtain ⟨x,acc,_⟩ := repair c z hc len good; exact ⟨x,acc⟩

private theorem attained (c : Clause) (z : List Bool) (hc : nonemptyClause c) :
    ∃ x, accepted c x ∧ Edit z x (clauseCost c z) := by
  obtain ⟨x,acc⟩ := satisfiable c hc
  obtain ⟨n,ed⟩ := anyEdit z x
  exact Nat.sInf_mem (show Set.Nonempty {k | ∃ t, accepted c t ∧ Edit z t k} from ⟨n,x,acc,ed⟩)

/-- Every assignment pays exactly its violation bit, even allowing indels. -/
theorem clause_distance (c : Clause) (z : List Bool) (hc : nonemptyClause c)
    (len : z.length=c.length) : clauseCost c z = if holds c z then 0 else 1 := by
  cases h : holds c z with
  | true =>
    have hi : clauseCost c z ≤ 0 := Nat.sInf_le ⟨z,⟨len,h⟩,identityEdit z⟩
    simp; omega
  | false =>
    obtain ⟨w,acc,ed⟩ := repair c z hc len h
    have hi : clauseCost c z ≤ 1 := Nat.sInf_le ⟨w,acc,ed⟩
    obtain ⟨x,ok,good⟩ := attained c z hc
    have nz : clauseCost c z ≠ 0 := by
      intro hz; obtain rfl := zero_eq good hz
      exact Bool.noConfusion (ok.2.symm.trans h)
    simp; omega

theorem score_assignment (cs : List Clause) (z : List Bool)
    (valid : ∀ c ∈ cs, nonemptyClause c ∧ z.length=c.length) :
    score cs z = violations cs z := by
  unfold score violations
  congr 1
  apply List.map_congr_left
  intro c mem
  exact clause_distance c z (valid c mem).1 (valid c mem).2

theorem wrong_length (cs : List Clause) (n : ℕ) (z : List Bool) (wrong : z.length≠n)
    (valid : ∀ c ∈ cs, nonemptyClause c ∧ c.length=n) : cs.length ≤ score cs z := by
  induction cs with
  | nil => simp [score]
  | cons c cs ih =>
    have ⟨hc,len⟩ := valid c (by simp)
    obtain ⟨x,acc,ed⟩ := attained c z hc
    have nz : clauseCost c z ≠ 0 := by
      intro hz
      obtain rfl := zero_eq ed hz
      exact wrong (acc.1.trans len)
    have lower := ih (fun c hc => valid c (by simp [hc]))
    simp [score] at lower ⊢
    omega


private theorem violations_le (cs : List Clause) (z : List Bool) : violations cs z ≤ cs.length := by
  induction cs with
  | nil => simp [violations]
  | cons c cs ih => cases h : holds c z <;> simp [violations,h] at ih ⊢ <;> omega

private theorem below_count {c : Clause} {cs : List Clause} {n : ℕ}
    (valid : ∀ C ∈ c::cs, nonemptyClause C ∧ C.length=n) :
    ∃ a, a.length=n ∧ score (c::cs) a < (c::cs).length := by
  obtain ⟨hc,hlen⟩ := valid c (by simp)
  obtain ⟨a,len,good⟩ := satisfiable c hc
  have ass := len.trans hlen
  refine ⟨a,ass,?_⟩
  rw [score_assignment _ _ (fun C mem => ⟨(valid _ mem).1,ass.trans (valid _ mem).2.symm⟩)]
  have := violations_le cs a
  simp [violations,good] at this ⊢
  omega

/-- Every global minimizer is exactly a minimum-violation assignment, and conversely. -/
theorem optimum_iff (c : Clause) (cs : List Clause) (n : ℕ) (z : List Bool)
    (valid : ∀ C ∈ c::cs, nonemptyClause C ∧ C.length=n) :
    (∀ x, score (c::cs) z ≤ score (c::cs) x) ↔
      z.length=n ∧ ∀ x, x.length=n → violations (c::cs) z ≤ violations (c::cs) x := by
  let G := c::cs
  have eq (a : List Bool) (len : a.length=n) : score G a = violations G a :=
    score_assignment _ _ (fun C mem => ⟨(valid _ mem).1,len.trans (valid _ mem).2.symm⟩)
  constructor
  · intro best
    obtain ⟨a,_,small⟩ := below_count valid
    have hz : z.length=n := by
      by_contra wrong
      have h := wrong_length G n z wrong valid
      have k := best a
      exact (not_lt_of_ge (h.trans k)) small
    exact ⟨hz,fun x hx => (eq z hz).ge.trans ((best x).trans (eq x hx).le)⟩
  · rintro ⟨hz,best⟩ x
    by_cases hx : x.length=n
    · exact (eq z hz).le.trans ((best x hx).trans (eq x hx).ge)
    · exact (eq z hz).le.trans ((violations_le G z).trans (wrong_length G n x hx valid))

/-- For a nonempty formula, all and only satisfying assignments give zero. -/
theorem zero_iff (c : Clause) (cs : List Clause) (n : ℕ) (z : List Bool)
    (valid : ∀ C ∈ c::cs, nonemptyClause C ∧ C.length=n) :
    score (c::cs) z = 0 ↔ z.length=n ∧ ∀ C ∈ c::cs, holds C z=true := by
  have vz (ds : List Clause) : violations ds z=0 ↔ ∀ C ∈ ds, holds C z=true := by
    induction ds with
    | nil => simp [violations]
    | cons a ds ih => cases h : holds a z <;> simp [violations,h] at ih ⊢ <;> simp_all
  by_cases len : z.length=n
  · rw [score_assignment _ _ (fun C mem => ⟨(valid _ mem).1,len.trans (valid _ mem).2.symm⟩),vz]
    simp [len]
  · have h := wrong_length (c::cs) n z len valid
    simp [len]; simp at h; omega

private theorem falseTail (n : ℕ) (z : List Bool) :
    holds (List.replicate n (fun _ => false)) z = false := by
  induction n generalizing z with
  | zero => simp [holds]
  | succ n ih => cases z <;> simp [List.replicate_succ,holds,ih]

/-- Arbitrary replication and opposite unit clauses give positive optimum and an arbitrary gap. -/
theorem positive_gap (cs : List Clause) (r n : ℕ) (z : List Bool) (len : z.length=n+1)
    (valid : ∀ C ∈ cs, nonemptyClause C ∧ C.length=n+1) :
    score (padded cs r n) z = r * violations cs z + 1 := by
  have pinOK (b : Bool) : nonemptyClause (pin n b) ∧ (pin n b).length=n+1 := by
    refine ⟨⟨_,List.mem_cons_self, b, by simp⟩,by simp [pin]⟩
  have good : ∀ C ∈ padded cs r n, nonemptyClause C ∧ z.length=C.length := by
    intro C mem
    rcases List.mem_append.mp mem with copy | ends
    · obtain ⟨D,hD,hC⟩ := List.mem_flatten.mp copy
      have h : D=cs := (List.mem_replicate.mp hD).2
      subst D
      exact ⟨(valid _ hC).1,len.trans (valid _ hC).2.symm⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ends
      rcases ends with rfl | rfl <;> exact ⟨(pinOK _).1,len.trans (pinOK _).2.symm⟩
  rw [score_assignment _ _ good]
  have app (a b : List Clause) : violations (a++b) z = violations a z + violations b z := by
    simp [violations]
  have mult : violations (List.replicate r cs).flatten z = r*violations cs z := by
    clear good
    induction r with
    | zero => simp [violations]
    | succ r ih => simp [List.replicate_succ,app,ih,Nat.succ_mul,Nat.add_comm]
  rw [padded,app,mult]
  cases z with
  | nil => simp at len
  | cons a z => cases a <;> simp [violations,pin,holds,falseTail]

end StarGraphs
