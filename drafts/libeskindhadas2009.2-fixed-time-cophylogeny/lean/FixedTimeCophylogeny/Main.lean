import FixedTimeCophylogeny.Host
namespace FixedTimeCophylogeny

theorem merger_constant {n m : ℕ} {I : Incidence n m} {hm : 2 ≤ m}
    {A : Assignment n m} (h : feasible I hm A) (v : Fin n) (j : Fin 3) :
    A.merge v j = colorEdge (decode A v) := by
  have ha := (timed_iff_allowed hm A).1 h.1
  obtain ⟨c0,h0⟩ := ha.2.2.1 v 0
  obtain ⟨c1,h1⟩ := ha.2.2.1 v 1
  obtain ⟨c2,h2⟩ := ha.2.2.1 v 2
  have hr := h.2.2.2 v
  have h01 : c0 = c1 := (color_stays_iff _ _).1 (by simpa [h0,h1] using hr.1)
  have h12 : c1 = c2 := (color_stays_iff _ _).1 (by simpa [h1,h2] using hr.2.1)
  have hd : decode A v = c0 := by simp [decode,h0,read_color]
  fin_cases j
  · simpa [hd] using h0
  · simpa [hd,h01] using h1
  · simpa [hd,h01,h12] using h2

theorem decode_proper {n m : ℕ} {I : Incidence n m} {hm : 2 ≤ m}
    {A : Assignment n m} (h : feasible I hm A) : proper I (decode A) := by
  intro e
  obtain ⟨k,hk⟩ := ((timed_iff_allowed hm A).1 h.1).2.1 e
  have hf := h.2.2.1 e
  rw [hk, merger_constant h, merger_constant h] at hf
  exact ((fork_table _ _ _).1 hf).1

theorem encode_feasible {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (c : Fin n → Color) (hc : proper I c) : feasible I hm (encode I c) := by
  constructor
  · apply (timed_iff_allowed hm _).2
    refine ⟨fun _ => rfl, ?_, ?_, fun _ => rfl⟩
    · intro e; exact ⟨_,rfl⟩
    · intro v j; exact ⟨_,rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i; exact Or.inl (stem_stays _)
    · intro e
      exact (fork_table _ _ _).2 ⟨hc e,rfl⟩
    · intro v
      exact ⟨(color_stays_iff _ _).2 rfl, (color_stays_iff _ _).2 rfl, color_tip _⟩

theorem decode_encode {n m : ℕ} (I : Incidence n m) (c : Fin n → Color) :
    decode (encode I c) = c := by
  funext v
  exact read_color (c v)

theorem encode_decode {n m : ℕ} {I : Incidence n m} {hm : 2 ≤ m}
    {A : Assignment n m} (h : feasible I hm A) : encode I (decode A) = A := by
  have ha := (timed_iff_allowed hm A).1 h.1
  have hs : (encode I (decode A)).stem = A.stem := by
    funext i; exact (ha.1 i).symm
  have ht : (encode I (decode A)).test = A.test := by
    funext e
    obtain ⟨k,hk⟩ := ha.2.1 e
    have hf := h.2.2.1 e
    rw [hk,merger_constant h,merger_constant h] at hf
    have he := ((fork_table _ _ _).1 hf).2
    simp [encode,hk,he]
  have hmrg : (encode I (decode A)).merge = A.merge := by
    funext v j; exact (merger_constant h v j).symm
  have htip : (encode I (decode A)).tip = A.tip := by
    funext v; exact (ha.2.2.2 v).symm
  calc
    encode I (decode A) =
        Assignment.mk (encode I (decode A)).stem (encode I (decode A)).test
          (encode I (decode A)).merge (encode I (decode A)).tip := rfl
    _ = Assignment.mk A.stem A.test A.merge A.tip := by rw [hs, ht, hmrg, htip]
    _ = A := rfl

def reconstructionEquiv {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    {c : Fin n → Color // proper I c} ≃ {A : Assignment n m // feasible I hm A} where
  toFun c := ⟨encode I c.val,encode_feasible I hm c.val c.property⟩
  invFun A := ⟨decode A.val,decode_proper A.property⟩
  left_inv c := by apply Subtype.ext; exact decode_encode I c.val
  right_inv A := by apply Subtype.ext; exact encode_decode A.property

theorem feasibility_iff_coloring {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    (∃ A, feasible I hm A) ↔ ∃ c, proper I c := by
  constructor
  · rintro ⟨A,hA⟩; exact ⟨decode A,decode_proper hA⟩
  · rintro ⟨c,hc⟩; exact ⟨encode I c,encode_feasible I hm c hc⟩

theorem association_map_bijection {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    Nonempty ({c : Fin n → Color // proper I c} ≃
      {A : Assignment n m // feasible I hm A}) := by
  exact ⟨reconstructionEquiv I hm⟩

theorem incidence_size {n m : ℕ} (I : Incidence n m) : m = 2*n := by
  have h := Fintype.card_congr I.port
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  omega

theorem every_port_once {n m : ℕ} (I : Incidence n m) (v : Fin n) (j : Fin 4) :
    ∃! p : Fin m × Fin 2, I.port p = (v,j) := by
  exact ⟨I.port.symm (v,j),I.port.apply_symm_apply _,
    fun p hp => I.port.injective (hp.trans (I.port.apply_symm_apply _).symm)⟩

theorem test_children_distinct {n m : ℕ} (I : Incidence n m) (e : Fin m) :
    (endpoint I e 0,portMerge I e 0) ≠ (endpoint I e 1,portMerge I e 1) := by
  intro h
  have hfirst := congrArg (fun pair : Fin n × Fin 3 => pair.1) h
  exact I.noLoop e hfirst

theorem parasite_node_count (n m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (ParasiteNode n m) = 2*m+4*n-1 := by
  simp only [ParasiteNode,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

theorem admissible_time_bound (n m : ℕ) (hm : 2 ≤ m) :
    m+11 ≤ 12 + Fintype.card (ParasiteNode n m) := by
  rw [parasite_node_count n m hm]
  omega

theorem cost_count (n m : ℕ) : fixedScore m n = 2*(m-1)+3*n := rfl

end FixedTimeCophylogeny
