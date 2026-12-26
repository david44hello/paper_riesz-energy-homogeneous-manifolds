# Kernel axiom audit

Lean reported dependencies for 8 distinct declarations in 8 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SphericalCrystallization.corollary_1_3_hexagonal` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.corollary_1_3_local_crystallization` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.corollary_1_3_uniform_distribution` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.epstein_zeta_continuation` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.leech_lattice_exists` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.theorem_1_1_upper_bounds` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.theorem_1_2_exact_second_order` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SphericalCrystallization.unit_sphere_is_homogeneous_manifold` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
