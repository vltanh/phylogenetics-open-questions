import RadiusNonuniqueness.Finite.MixtureRows6

set_option autoImplicit false

namespace RadiusNonuniqueness

/-- The complete original certificate, assembled from bounded-size kernel checks. -/
theorem mixture_certificate : Certified mixture := by
  rw [← mixture_table_correct, ← fastMixtureTable_correct]
  intro t u hne
  fin_cases t
  · exact mixture_row_0 u hne
  · exact mixture_row_1 u hne
  · exact mixture_row_2 u hne
  · exact mixture_row_3 u hne
  · exact mixture_row_4 u hne
  · exact mixture_row_5 u hne
  · exact mixture_row_6 u hne
  · exact mixture_row_7 u hne
  · exact mixture_row_8 u hne
  · exact mixture_row_9 u hne
  · exact mixture_row_10 u hne
  · exact mixture_row_11 u hne
  · exact mixture_row_12 u hne
  · exact mixture_row_13 u hne
  · exact mixture_row_14 u hne
  · exact mixture_row_15 u hne
  · exact mixture_row_16 u hne
  · exact mixture_row_17 u hne
  · exact mixture_row_18 u hne
  · exact mixture_row_19 u hne
  · exact mixture_row_20 u hne
  · exact mixture_row_21 u hne
  · exact mixture_row_22 u hne
  · exact mixture_row_23 u hne
  · exact mixture_row_24 u hne
  · exact mixture_row_25 u hne
  · exact mixture_row_26 u hne
  · exact mixture_row_27 u hne
  · exact mixture_row_28 u hne
  · exact mixture_row_29 u hne
  · exact mixture_row_30 u hne
  · exact mixture_row_31 u hne
  · exact mixture_row_32 u hne
  · exact mixture_row_33 u hne
  · exact mixture_row_34 u hne
  · exact mixture_row_35 u hne
  · exact mixture_row_36 u hne
  · exact mixture_row_37 u hne
  · exact mixture_row_38 u hne
  · exact mixture_row_39 u hne
  · exact mixture_row_40 u hne
  · exact mixture_row_41 u hne
  · exact mixture_row_42 u hne
  · exact mixture_row_43 u hne
  · exact mixture_row_44 u hne
  · exact mixture_row_45 u hne
  · exact mixture_row_46 u hne
  · exact mixture_row_47 u hne
  · exact mixture_row_48 u hne
  · exact mixture_row_49 u hne
  · exact mixture_row_50 u hne
  · exact mixture_row_51 u hne
  · exact mixture_row_52 u hne
  · exact mixture_row_53 u hne
  · exact mixture_row_54 u hne
  · exact mixture_row_55 u hne
  · exact mixture_row_56 u hne
  · exact mixture_row_57 u hne
  · exact mixture_row_58 u hne
  · exact mixture_row_59 u hne
  · exact mixture_row_60 u hne
  · exact mixture_row_61 u hne
  · exact mixture_row_62 u hne
  · exact mixture_row_63 u hne
  · exact mixture_row_64 u hne
  · exact mixture_row_65 u hne
  · exact mixture_row_66 u hne
  · exact mixture_row_67 u hne
  · exact mixture_row_68 u hne
  · exact mixture_row_69 u hne
  · exact mixture_row_70 u hne
  · exact mixture_row_71 u hne
  · exact mixture_row_72 u hne
  · exact mixture_row_73 u hne
  · exact mixture_row_74 u hne
  · exact mixture_row_75 u hne
  · exact mixture_row_76 u hne
  · exact mixture_row_77 u hne
  · exact mixture_row_78 u hne
  · exact mixture_row_79 u hne
  · exact mixture_row_80 u hne
  · exact mixture_row_81 u hne
  · exact mixture_row_82 u hne
  · exact mixture_row_83 u hne
  · exact mixture_row_84 u hne
  · exact mixture_row_85 u hne
  · exact mixture_row_86 u hne
  · exact mixture_row_87 u hne
  · exact mixture_row_88 u hne
  · exact mixture_row_89 u hne
  · exact mixture_row_90 u hne
  · exact mixture_row_91 u hne
  · exact mixture_row_92 u hne
  · exact mixture_row_93 u hne
  · exact mixture_row_94 u hne
  · exact mixture_row_95 u hne
  · exact mixture_row_96 u hne
  · exact mixture_row_97 u hne
  · exact mixture_row_98 u hne
  · exact mixture_row_99 u hne
  · exact mixture_row_100 u hne
  · exact mixture_row_101 u hne
  · exact mixture_row_102 u hne
  · exact mixture_row_103 u hne
  · exact mixture_row_104 u hne

end RadiusNonuniqueness
