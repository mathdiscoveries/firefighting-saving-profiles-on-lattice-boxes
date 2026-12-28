# Saving profiles of escaping fires on lattice boxes (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A fire starts at one vertex `s_n` of a box `Q_n = ∏ᵢ {0, …, N_{i,n} - 1}` in dimension `d` and spreads
in every turn to all undefended neighbours. Before each spread a prescribed number of unburnt
vertices anywhere in the box may be defended. This package determines where the saved vertices of an
escaping fire can lie in the limit, how many can be saved at most, and what happens at constant
strength, at the next strengths and in slabs.

## Results

The package proves all 7 theorems that `comparator.json` lists. Their statements are in
`Challenge.lean`. They have no external hypotheses, and no cited theorem is assumed.

**Setup for 1 to 4.** The sides satisfy `N_{i,n}/n → a_i` with some `a_i > 0`, and `s_n/n → z`. `Q` is
the limiting box `∏ᵢ [0, a_i]`, and `R` is the largest distance `‖x - z‖₁` of a point `x` of `Q`.
`S_n` is the largest number of vertices that a legal strategy saves.

**Setup for 1 to 3.** Let `d ≥ 2`. At most `g_n(t)` vertices are defended on turn `t`. The scale
`M_n > 0` tends to infinity with `n M_n = o(|Q_n|)`, and the allowances through turn `⌊u n⌋` divided by
`M_n` tend to `F(u)` for every `u ≥ 0`, where `F` is continuous and nondecreasing with `F(0) = 0`.

1. `first_scale_and_ratio_subsequence`. For all large `n` there is a smallest `T_n ≥ 1` with
   `∏ᵢ min(T_n, N_{i,n}) = T_n M_n`. Along some subsequence all ratios `N_{i,n}/T_n` converge in
   `[0, ∞]`.
2. `layer_density_bijection`. If `N_{i,n}/T_n → α_i ∈ [0, ∞]` for all `i`, then at least two `α_i` are
   infinite. The derivative `A` of the limiting corner volume `V` on `[0, ∞)`, a right derivative at
   `0`, is a continuous strictly increasing bijection of `[0, ∞)` onto itself.
3. `saving_profile_classification`. Assume that the side ratios converge as in 2 and that some legal
   sequence of strategies is escaping: for some turns `u_n = o(n)`, the number of vertices burning
   after `u_n` spreads divided by `T_n M_n` tends to infinity. Then the weak subsequential limits of
   the measures `(T_n M_n)⁻¹ ∑ δ_{v/n}` over the saved vertices `v`, taken over all legal escaping
   sequences, are exactly the zero measure and the finite or countably infinite sums
   `∑ H_{q(x)}(b_x) δ_x` over distinct points `x` of `Q`, with `b_x > 0` and
   `∑_{‖x-z‖₁ ≤ r} b_x ≤ F(r)` for every `r ≥ 0`. Here `H_q(b) = 2^q V(A⁻¹(b/2^q))`, and `q(x)` counts
   the coordinates with `0 < x_i < a_i`. Each of these measures is a limit along the full sequence. The
   sharp bound for the limiting normalized number of saved vertices is `H_0(F(R))`. If `F(R) > 0`,
   every limit of that mass is a point mass at one corner `x` of `Q` with `F(‖x-z‖₁) = F(R)`.
4. `constant_strength_escape_and_optimum`. Let `d ≥ 3`, let every side tend to infinity, let
   `n² = o(|Q_n|)`, let at least `f` coordinates of `s_n` recede from both endpoints, and let
   `1 ≤ k ≤ d + f - 2`. With `k` firefighters per turn and `M_n = n`, every legal sequence is escaping
   and the budget hypotheses hold with `F(r) = k r`. If the side ratios converge, then
   `S_n/(T_n n) → H_0(kR)`, and the limits are classified as in 3. Without that convergence, `S_n` is
   asymptotic to the number of vertices with coordinate sum at most `h_n`, where `h_n` is the smallest
   sum whose layer has at least `k R n` vertices. If a legal sequence saves `(1 + o(1)) S_n` vertices,
   every weak subsequential limit of its measures is a positive point mass at one corner at distance
   `R` from `z`.
5. `exact_next_strengths`. Let `d ≥ 2`, let every side tend to infinity, and let exactly `f`
   coordinates of `s_n` recede from both endpoints while every other coordinate is an endpoint for
   every `n ≥ 1`. For a constant number `k` of firefighters per turn and all large `n`:
   `S_n = |Q_n| - 2` if `f ≥ 1` and `k = d + f - 1`, `S_n = |Q_n| - 1 - minᵢ (N_{i,n} - 1)` if `f = 0` and
   `k = d - 1`, and `S_n = |Q_n| - 1` if `k ≥ d + f`.
6. `slab_crossover`. For the boxes `P_n × P_n × P_{w_n}` with `w_n ≥ 1`, `w_n → ∞` and `w_n = o(n)`, one
   firefighter per turn and `s_n/n → z`, put `b = R`. Then `S_n` is asymptotic to
   `n^(3/2) Λ_b(w_n/√n)`, where `Λ_b(c) = b²/(2c) + c³/24` for `0 < c ≤ √(2b)` and
   `Λ_b(c) = (√2/3) b^(3/2)` for larger `c`. The theorem also gives the two extreme ranges, and it
   shows that `Λ_b` is not a constant times a power of `c` on `0 < c ≤ √(2b)`.
7. `saving_profiles_on_boxes`. The six results in one statement, each under its own hypotheses. The
   exact values of 5 are stated there for `d ≥ 3`, `n² = o(|Q_n|)` and boxes as in the setup for 1 to 4.

The library has no `sorry` and no `native_decide`. The theorems use only the axioms `propext`,
`Classical.choice` and `Quot.sound`. `Challenge.lean` contains the statements with `sorry` in place of the
proofs.

## Layout

The modules listed below are in `SharpClassificationSavingProfilesUnrestricted/`. The root module
`SharpClassificationSavingProfilesUnrestricted.lean` is beside that directory and imports `Main` and `Sanity`.

- `Defs`: the definitions, the same as in `Challenge.lean`.
- `Process`, `Scale`, `Counts`, `Volume`, `Density`: the fire, the first scale, corner counts and their
  limits.
- `Cut`, `Stage`, `Setting`, `Burn`: cut and time estimates. Almost every vertex burns near its distance
  time.
- `Iso2D`, `Iso`, `IsoLimit`: the vertex-isoperimetric bound.
- `Local`, `CrudePhase`, `LocalBound`: the local upper bound for the savings.
- `LimitMeasure`, `Grid`, `Necessity`, `Profiles`: every limit is one of the listed measures.
- `Spheres`, `Realize`, `Sufficiency`, `Profile`: every listed measure is a limit.
- `Expansion`, `Cone`, `ConeFire`, `Escape`, `Constant`, `NextStrength`: constant strength.
- `SlabCounts`, `Slab`: slabs.
- `Main`: the combined theorem.
- `Elementary`, `Sanity`: examples that satisfy the hypotheses of each compared theorem, and positive
  and negative tests for the definitions and predicates in `Defs`.
- `Verify`: prints the axioms of the seven compared theorems and of the other declarations that it
  lists.

`lean-proof.md` goes through the written proof `sources/proof.md` and names the Lean theorem for each
step. `BARRIERS.md` gives the status of each theorem.

## Prior work

Where an arXiv link is given, theorem numbers are those of the arXiv version.

- Ping Wang and Stephanie A. Moeller, *Fire control on graphs*, J. Combin. Math. Combin. Comput. 41
  (2002), 19–34. Theorem 4.4 contains a fire in a regular graph of degree `r` in two turns with `r - 1`
  firefighters. The first case of result 5 adapts this strategy to boxes.
- Mike Develin and Stephen G. Hartke, *Fire containment in grids of dimension three and higher*,
  Discrete Appl. Math. 155 (2007), 2257–2268, [arXiv:math/0409195](https://arxiv.org/abs/math/0409195).
  For `d ≥ 3`, Theorem 6 shows that a fire from one vertex of the infinite `d`-dimensional grid needs
  `2d - 1` firefighters. The escape part of result 4 adapts the method, which follows the layers of the
  fire and keeps account of firefighters placed in advance. Theorem 10 bounds the number of vertices
  that one firefighter saves in `P_n × P_n × P_n` by `O(n²)`.
- Béla Bollobás and Imre Leader, *Compressions and isoperimetric inequalities*, J. Combin. Theory Ser. A
  56 (1991), 47–62, and Hosien S. Moghadam, *Bandwidth of the product of n paths*, Congr. Numer. 173
  (2005), 3–15. The written proof uses their vertex-isoperimetric theorem for products of paths, in the
  form of Theorem 2.5 of Yota Otachi and Ryohei Suda, *Bandwidth and pathwidth of three-dimensional
  grids*, Discrete Math. 311 (2011), 881–887, [arXiv:1101.0964](https://arxiv.org/abs/1101.0964). Lean
  proves a weaker bound in its place, also by compressions.
- Andrea C. Burgess, John Marcoux and David A. Pike, *Firefighting with a distance-based restriction*,
  Discrete Appl. Math. 378 (2026), 480–491, [arXiv:2204.01908](https://arxiv.org/abs/2204.01908). This
  study started from their paper on firefighters with bounded movement.
- Tomáš Gavenčiak, Jan Kratochvíl and Paweł Prałat, *Firefighting on square, hexagonal, and triangular
  grids*, Discrete Math. 337 (2014), 142–155, [arXiv:1305.7076](https://arxiv.org/abs/1305.7076).
- Arye Deutsch, Ohad Noy Feldheim and Rani Hod, *Multi-layered planar firefighting*, Discrete Math. 345
  (2022), 113103, [arXiv:2105.03759](https://arxiv.org/abs/2105.03759).
- Marc Demange, David Ellison and Raffaella Gentilini, *Online Firefighting on Grids*,
  [arXiv:1907.07450](https://arxiv.org/abs/1907.07450).
- Anthony Bonato, *How to cool a grid*, [arXiv:2612.06458](https://arxiv.org/abs/2612.06458).

## Notes on the sources

`sources/verify.py` holds the finite tests that Section 11 of `sources/proof.md` and of `lean-proof.md`
describes. It needs only the Python standard library. No proof uses it.

In Section 5 of `sources/proof.md`, the rectangle `K` must be such that each interval `[c_i, d_i]` contains at
most one endpoint of `[0, a_i]`. Otherwise no `η` as chosen there exists. Points and all sufficiently small
rectangles satisfy this.

In the last paragraph of Section 7 of `sources/proof.md`, the family for `n < n_1` is the common prefix alone.

In Section 8 of `sources/proof.md`, the sign given to a zero value is fixed once for each free coordinate
and is the same for all displacements, as in `enc` in `Cone`.

`sources/litsearch.md` is the search log as it was written. These remarks correct it.

- **Restatement A and the general profile claim in Restatement B** leave out hypotheses of result 3. The
  budget limit `F` must be continuous with `F(0) = 0`, `T_n` is the smallest solution at least `1`, the
  ratios `N_{i,n}/T_n` must converge, and a legal escaping sequence must exist. Without continuity the
  claim fails. In `P_n × P_n × P_n` with a corner start, `M_n = n` and all `n` placements allowed on turn
  `3n` only, `F` jumps to `1` at `R = 3`, but the whole box has burned by turn `3(n - 1)`.
- **Restatement B, constant strength.** Result 4 assumes that every side tends to infinity. Without this
  hypothesis the guarantee of escape can fail. In `P_n × P_n × P_n × P_1` with a corner start and `k = 2`,
  two defenses per turn confine the fire to a line of at most `n` vertices. The formula with `H_0(kR)`
  also needs convergent side ratios. For corner starts, `k = 1` and slabs whose width alternates between
  `⌊√n⌋` and `⌊2√n⌋`, the coefficients of `n^(3/2)` along the two subsequences are `49/24` and `4/3`. The
  count of vertices with coordinate sum at most `h_n` needs no such convergence.
- **Restatement B, next strengths.** These need exactly `f` coordinates of `s_n` that recede from both
  endpoints and every other coordinate at an endpoint for every `n ≥ 1`, as in result 5. In
  `P_n × P_n × P_n`, take `s_n = (0, 0, 0)` for `n = 1, 2` and `s_n = (1, 0, 0)` for `n ≥ 3`. Then
  `f = 0`. For every `n ≥ 3`, three defenses cannot protect all four neighbours of `s_n`. The value at
  `k = d + f - 1` also depends on whether `f = 0`.
- **C2 (Otachi and Suda).** Theorem 2.5 and Corollary 2.6 give the order and the equality of the three
  widths. The explicit formulas are in Theorems 3.1 and 4.2.
- **C3 (Bonato).** A round adds a source only if a vertex is still uncooled after propagation. Theorems 1
  and 2 give a recurrence on every grid, and rectangles have an exact formula. The exact formula for
  `H □ P_n` in Theorem 8 assumes `n ≥ diam(H) + 1`, and Theorem 9 gives an estimate for the other lengths.
- **C5 (Gavenčiak, Kratochvíl and Prałat).** Theorem 1 gives the two bounds for finite squares.
  Conjecture 2 proposes the limit `5/8`. The value `1/4` for the infinite square grid is Theorem 10.
- **C6 (Wang and Moeller).** Theorem 2.1 states `MVS(P_3 × P_3 × P_n, (1,1,1)) = 9n - 33` for `n ≥ 6` only.
- **C9 (Demange, Ellison and Gentilini).** Theorem 1 says that the cumulative condition
  `f_1 + … + f_N ≥ 4N` for some `N` suffices offline and does not suffice online. Theorem 2 gives an online
  strategy if, in addition, there is an `M` with `f_i = 0` for `i < M` and `f_i ≥ 1` for `i ≥ M`. The
  sequence `1, 0, 11, 1, 1, …` meets the condition in the log and not this one.

## Verification

```sh
lake build
lake env lean SharpClassificationSavingProfilesUnrestricted/Verify.lean
```

Companion page:
https://mathdiscoveries.org/results/firefighting-saving-profiles-on-lattice-boxes

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after the audit, with its Lean code unchanged, also carries its digest at the audit.
