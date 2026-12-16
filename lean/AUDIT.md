# Kernel axiom audit

Lean reported dependencies for 44 distinct declarations in 44 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SectionConj.sec10_coarsening` | 28 | `Quot.sound`, `propext` |
| `SectionConj.sec10_infinitesimals` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec11_eq23_new_rank` | 32 | `Quot.sound`, `propext` |
| `SectionConj.sec11_kummer_genus` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec11_raynaud_prime` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec12_eq25_projector` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec12_eq27_count` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec12_eq27_lt_rank` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec12_eq28_index` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec12_fixed_lift` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec13_artin_schreier_genus` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec13_eq29_depth` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec13_eq30` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec13_p_over_lam` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec13_uniformizer_exponents` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec14_base_change_index` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec14_irrational_level` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec14_tie_rational` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec15_eq35_annuli` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec15_relative_error` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec15_term_inversion` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec2_eq5_degree_bound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec2_eq6_genus_bound` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec2_eq6_parenthesis` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec2_hurwitz_degree_one` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec2_numerics` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec2_two_strict_steps` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec3_local_kummer_injective` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec3_weight_mismatch` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec5_eq12_contradiction` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec5_lie_perfect` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec6_baer_difference` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec6_fg_divisible_eq_zero` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec7_coprime_hom_trivial` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec7_finite_index_zero` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec7_simultaneous_vanishing` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec8_congruence_power` | 22 | `Quot.sound`, `propext` |
| `SectionConj.sec8_frattini_generation` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec8_integral_tests` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec8_rational_kummer_torsion` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec8_sah_coboundary` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec8_sah_identity` | 20 | `propext` |
| `SectionConj.sec8_section_descent` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConj.sec9_eq20_branch_points` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
