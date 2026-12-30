module
public import InsertionRadius.Cuts
@[expose] public noncomputable section
namespace InsertionRadius

variable {n c q : ℕ} {s t x : Word}

theorem no_letters : Path n s [] ↔ s.length ≤ n := by
  induction s generalizing n with
  | nil => exact ⟨fun _ => Nat.zero_le _,fun _ => .nil⟩
  | cons a s ih =>
    constructor
    · intro h; simpa using h.band.1
    intro h
    rw [show n=n-1+1 by simp at h; omega]
    exact .drop a (ih.mpr (by simp at h; omega))

theorem first_column : Path n s (c::x) ↔ ∃ t k, Emit c s t k ∧ k ≤ n ∧ Path (n-k) t x := by
  constructor
  · induction s generalizing n with
    | nil =>
      intro h
      cases h with
      | add _ g => exact ⟨_,1,.gap _,by omega,g⟩
    | cons a s ih =>
      intro h
      cases h with
      | drop _ g =>
        obtain ⟨t,k,e,b,p⟩ := ih g
        exact ⟨t,k+1,e.skip a,by omega,p.more (by omega)⟩
      | add _ g => exact ⟨_,1,.gap _,by omega,g⟩
      | @pair _ i _ _ _ _ ok g => exact ⟨_,i,.head _ ok,by omega,g.more (by omega)⟩
  rintro ⟨t,k,e,l,g⟩
  induction e generalizing n with
  | gap => exact (g.add _).more (by omega)
  | head _ p => exact (g.pair p).more (by omega)
  | skip a _ ih => exact ((ih (n:=n-1) (by omega) (g.more (by omega))).drop a).more (by omega)

theorem sync_spec (A : Finset ℕ) (v : Fin q → Word) (b : Fin q → ℕ) (h : ℕ) :
    sync A v b h ↔ ∃ x : Word, x.length ≤ h ∧ (∀ a ∈ x, a ∈ A) ∧ ∀ i, Path (b i) (v i) x := by
  induction h generalizing v b with
  | zero => simp [sync,no_letters]
  | succ h ih =>
    rw [sync]
    constructor
    · rintro (endHere|⟨c,hc,u,k,step,rec⟩)
      · exact ⟨[],by simp,by simp,fun i => no_letters.mpr (endHere i)⟩
      obtain ⟨x,len,letters,path⟩ := (ih u _).mp rec
      refine ⟨c::x,by simpa using len,?_,fun i => first_column.mpr
        ⟨_,_,(step i).1,(step i).2,path i⟩⟩
      simpa using And.intro hc letters
    rintro ⟨_|⟨c,x⟩,len,letters,path⟩
    · exact .inl (fun i => no_letters.mp (path i))
    choose u k step le rest using fun i => first_column.mp (path i)
    exact .inr ⟨c,letters _ (List.mem_cons_self ..),u,k,fun i => ⟨step i,le i⟩,
      (ih u _).mpr ⟨x,by simpa using len,fun _ a => letters _ (List.mem_cons_of_mem _ a),rest⟩⟩

theorem map_path (f : ℕ → ℕ) (h : Path n s x) : Path n (s.map f) (x.map f) := by
  induction h with
  | nil => exact .nil
  | add _ _ ih => exact ih.add _
  | drop _ _ ih => exact ih.drop _
  | pair p _ ih => exact ih.pair (p.imp_left (congrArg f))

theorem center_decision (A : Finset ℕ) (ha : A.Nonempty) (v : Fin q → Word)
    (inside : ∀ i, ∀ c ∈ v i, c ∈ A) (w : Fin q) (r : ℕ) :
    sync A v (fun _ => r) ((v w).length+r) ↔ ∃ x, ∀ i, Path r (v i) x := by
  rw [sync_spec]
  constructor
  · rintro ⟨x,_,_,h⟩
    exact ⟨x,h⟩
  obtain ⟨a,ha⟩ := ha
  rintro ⟨x,h⟩
  let f := fun c => if c ∈ A then c else a
  have fix (i) : (v i).map f = v i := by
    have : (v i).map f = (v i).map id :=
      List.map_congr_left (fun c hc => by simp [f,inside i c hc])
    simpa using this
  refine ⟨x.map f,by simpa using (h w).band.2,?_,fun i => ?_⟩
  · intro c hc
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
    unfold f; split <;> assumption
  simpa only [fix] using map_path f (h i)

end InsertionRadius
