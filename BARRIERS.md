# Formalization status

**Remaining barriers: 0 of 7 compared theorems. External hypotheses: 0.**

All 7 theorems listed in `comparator.json` are proved in Lean 4 without `sorry` and without
`native_decide`. They use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The placeholders
in `Challenge.lean` belong to the statement file and not to the library.

| # | Compared theorem | Status | Main modules |
|---|---|---|---|
| 1 | `first_scale_and_ratio_subsequence` | proved | `Scale` |
| 2 | `layer_density_bijection` | proved | `Volume`, `Density` |
| 3 | `saving_profile_classification` | proved | `LocalBound`, `Necessity`, `Sufficiency`, `Profile` |
| 4 | `constant_strength_escape_and_optimum` | proved | `ConeFire`, `Escape`, `Constant` |
| 5 | `exact_next_strengths` | proved | `ConeFire`, `NextStrength` |
| 6 | `slab_crossover` | proved | `SlabCounts`, `Slab` |
| 7 | `saving_profiles_on_boxes` | proved | `Main` |

## Cited results that are not assumed

The written proof uses two known theorems that the library does not assume.

- **The vertex-isoperimetric theorem for products of paths** (Moghadam; Bollobás and Leader; Theorem 2.5
  of Otachi and Suda). The library does not prove the theorem itself. It proves the weaker one-sided
  bound `one_sided` in `Iso`, in which the radius of the comparison ball is larger by `2 (d - 1)`. This
  is enough for the limit.
- **The Brunn–Minkowski inequality.** The library uses the log-concavity of the corner counts instead
  (`ballCount_logConc` in `Density`).

## Not formalized

The finite computations of Section 11 of the written proof are illustrations. No step of the proof uses
them.
