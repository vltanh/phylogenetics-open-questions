import WeightedConversion.ConeHidden

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

/-- Lower an original duplication whose two observed daughters both continue
in the left species daughter. If converted, split its old paired loss and
move the second complementary extinct subtree there. -/
theorem lower_left {Z A B : Tree α} (K : Context Z (.fork A B))
    (X Y : History A) (E F : History B)
    (hE : Normal E) (hpE : E.project = none)
    (hF : Normal F) (hpF : F.project = none)
    (P : Pairing (K.fill (.dup (.split X E) (.split Y F)))) : Improves P := by
  let s := Tree.fork A B
  have hED := normal_none_dups E hE hpE
  have hFD := normal_none_dups F hF hpF
  have hsize : A.size < s.size := by
    have h := size_pos B
    simp only [s,Tree.size]
    omega
  by_cases hs : s ∈ P.converted
  · have hKL : s ∈ K.losses := by
      apply K.converted_loss_outside _ P hs
      intro h
      rcases Multiset.mem_add.mp h with h | h
      · exact split_no_root_loss X E h
      · exact split_no_root_loss Y F h
    let W : History s := .split (.loss A) F
    have hpW : W.project = none := by simp [W,History.project,hpF,merge]
    rcases K.graft_loss W hpW hKL with ⟨K',hkP,hkD,hkL⟩
    have hkD' : K'.dups = K.dups := by simpa [W,History.dups,hFD] using hkD
    let Q := K'.fill (.split (.dup X Y) E)
    have hd : Q.dups + {s} =
        (K.fill (.dup (.split X E) (.split Y F))).dups + {A} := by
      simp [Q,s,History.dups,hED,hFD,hkD',add_assoc,add_left_comm,add_comm,Multiset.cons_swap]
    have hl : Q.losses + {s} =
        (K.fill (.dup (.split X E) (.split Y F))).losses + {A} := by
      simpa [Q,W,Context.fill_losses,History.losses,add_assoc,add_left_comm,add_comm] using
        congrArg (fun M => M + X.losses + Y.losses + E.losses) hkL
    refine ⟨Q,shiftPairing P s A hs hd hl,?_,mass_shift s A hd hsize,
      shift_dominates P s A hs hd hl⟩
    simpa [Q,Context.fill_project,History.project,hpE,hpF,hkP] using
      optionIso_refl (K.project (merge X.project Y.project))
  · let Q := K.fill (.split (.dup X Y) E)
    have hd : Q.dups + {s} =
        (K.fill (.dup (.split X E) (.split Y F))).dups + {A} := by
      simp [Q,s,History.dups,hED,hFD,add_assoc,add_left_comm,add_comm,Multiset.cons_swap]
    have hl : (K.fill (.dup (.split X E) (.split Y F))).losses = Q.losses + F.losses := by
      simp [Q,History.losses,add_assoc,add_left_comm,add_comm]
    have hbudget := unpaired_bound P s {A} hs hd
    refine ⟨Q,prunePairing P F.losses hbudget hl,?_,mass_shift s A hd hsize,
      prune_dominates P F.losses hbudget hl (count_shift s A hd)⟩
    simpa [Q,Context.fill_project,History.project,hpE,hpF] using
      optionIso_refl (K.project (merge X.project Y.project))

/-- The symmetric species-daughter lowering. This is a different typed
constructor, so the right-hand case is stated and proved explicitly. -/
theorem lower_right {Z A B : Tree α} (K : Context Z (.fork A B))
    (X Y : History B) (E F : History A)
    (hE : Normal E) (hpE : E.project = none)
    (hF : Normal F) (hpF : F.project = none)
    (P : Pairing (K.fill (.dup (.split E X) (.split F Y)))) : Improves P := by
  let s := Tree.fork A B
  have hED := normal_none_dups E hE hpE
  have hFD := normal_none_dups F hF hpF
  have hsize : B.size < s.size := by
    have h := size_pos A
    simp only [s,Tree.size]
    omega
  by_cases hs : s ∈ P.converted
  · have hKL : s ∈ K.losses := by
      apply K.converted_loss_outside _ P hs
      intro h
      rcases Multiset.mem_add.mp h with h | h
      · exact split_no_root_loss E X h
      · exact split_no_root_loss F Y h
    let W : History s := .split F (.loss B)
    have hpW : W.project = none := by simp [W,History.project,hpF,merge]
    rcases K.graft_loss W hpW hKL with ⟨K',hkP,hkD,hkL⟩
    have hkD' : K'.dups = K.dups := by simpa [W,History.dups,hFD] using hkD
    let Q := K'.fill (.split E (.dup X Y))
    have hd : Q.dups + {s} =
        (K.fill (.dup (.split E X) (.split F Y))).dups + {B} := by
      simp [Q,s,History.dups,hED,hFD,hkD',add_assoc,add_left_comm,add_comm,Multiset.cons_swap]
    have hl : Q.losses + {s} =
        (K.fill (.dup (.split E X) (.split F Y))).losses + {B} := by
      simpa [Q,W,Context.fill_losses,History.losses,add_assoc,add_left_comm,add_comm] using
        congrArg (fun M => M + X.losses + Y.losses + E.losses) hkL
    refine ⟨Q,shiftPairing P s B hs hd hl,?_,mass_shift s B hd hsize,
      shift_dominates P s B hs hd hl⟩
    simpa [Q,Context.fill_project,History.project,hpE,hpF,hkP] using
      optionIso_refl (K.project (merge X.project Y.project))
  · let Q := K.fill (.split E (.dup X Y))
    have hd : Q.dups + {s} =
        (K.fill (.dup (.split E X) (.split F Y))).dups + {B} := by
      simp [Q,s,History.dups,hED,hFD,add_assoc,add_left_comm,add_comm,Multiset.cons_swap]
    have hl : (K.fill (.dup (.split E X) (.split F Y))).losses = Q.losses + F.losses := by
      simp [Q,History.losses,add_assoc,add_left_comm,add_comm]
    have hbudget := unpaired_bound P s {B} hs hd
    refine ⟨Q,prunePairing P F.losses hbudget hl,?_,mass_shift s B hd hsize,
      prune_dominates P F.losses hbudget hl (count_shift s B hd)⟩
    simpa [Q,Context.fill_project,History.project,hpE,hpF] using
      optionIso_refl (K.project (merge X.project Y.project))

/-- An original duplication whose observed daughters occupy opposite species
daughters is replaced by a speciation. Its two extinct complements are either
pruned or transplanted together at the old paired loss. -/
theorem remove_surplus {Z A B : Tree α} (K : Context Z (.fork A B))
    (X : History A) (Y : History B) (E : History B) (F : History A)
    (hE : Normal E) (hpE : E.project = none)
    (hF : Normal F) (hpF : F.project = none)
    (P : Pairing (K.fill (.dup (.split X E) (.split F Y)))) : Improves P := by
  let s := Tree.fork A B
  have hED := normal_none_dups E hE hpE
  have hFD := normal_none_dups F hF hpF
  by_cases hs : s ∈ P.converted
  · have hKL : s ∈ K.losses := by
      apply K.converted_loss_outside _ P hs
      intro h
      rcases Multiset.mem_add.mp h with h | h
      · exact split_no_root_loss X E h
      · exact split_no_root_loss F Y h
    let W : History s := .split F E
    have hpW : W.project = none := by simp [W,History.project,hpE,hpF,merge]
    rcases K.graft_loss W hpW hKL with ⟨K',hkP,hkD,hkL⟩
    have hkD' : K'.dups = K.dups := by simpa [W,History.dups,hED,hFD] using hkD
    let Q := K'.fill (.split X Y)
    have hd : Q.dups + {s} =
        (K.fill (.dup (.split X E) (.split F Y))).dups := by
      simp [Q,s,History.dups,hED,hFD,hkD',add_assoc,add_left_comm,add_comm,Multiset.cons_swap]
    have hl : Q.losses + {s} =
        (K.fill (.dup (.split X E) (.split F Y))).losses := by
      simpa [Q,W,Context.fill_losses,History.losses,add_assoc,add_left_comm,add_comm] using
        congrArg (fun M => M + X.losses + Y.losses) hkL
    refine ⟨Q,dropPairing P s hd hl,?_,mass_drop s hd,drop_dominates P s hs hd hl⟩
    simpa [Q,Context.fill_project,History.project,hpE,hpF,hkP] using
      optionIso_refl (K.project (merge X.project Y.project))
  · let Q := K.fill (.split X Y)
    have hd : Q.dups + {s} =
        (K.fill (.dup (.split X E) (.split F Y))).dups := by
      simp [Q,s,History.dups,hED,hFD,add_assoc,add_left_comm,add_comm,Multiset.cons_swap]
    have hl : (K.fill (.dup (.split X E) (.split F Y))).losses =
        Q.losses + (E.losses + F.losses) := by
      simp [Q,History.losses,add_assoc,add_left_comm,add_comm]
    have hbudget := unpaired_bound P s 0 hs (by simpa using hd)
    refine ⟨Q,prunePairing P (E.losses+F.losses) hbudget hl,?_,mass_drop s hd,
      prune_dominates P (E.losses+F.losses) hbudget hl (count_drop s hd)⟩
    simpa [Q,Context.fill_project,History.project,hpE,hpF] using
      optionIso_refl (K.project (merge X.project Y.project))

end Cone
end WeightedConversion
