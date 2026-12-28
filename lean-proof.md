# How the Lean proof follows the written proof

The written proof is `sources/proof.md`. This file goes through it from start to end. For every
lemma and every separate argument it names the Lean theorem that proves it, or the theorem that
takes its place. **Replaced** means that Lean proves something else that is enough for the later
steps, and the row says what that is.

All names are in the namespace `SharpClassificationSavingProfilesUnrestricted`. The module is given
in brackets. All seven compared theorems are proved without external hypotheses: no cited theorem
is assumed.

## Notation

| written | Lean |
|---|---|
| `Q_n`, `s`, `B_t`, `D_t`, `E_n`, `S_n` | `box (N n)`, `s n`, `burning`, `defended`, `saved`, `maxSaved` |
| `V_n`, `T`, `P = T M`, `W` | `boxVolume (N n)`, `firstScale (N n) (M n)`, their product with `M n`, `(box (N n)).card` |
| `C_n(h)`, `L_n(h)` | `ballCount (N n) h`, `layerCount (N n) h` |
| `V`, `A`, `A^(-1)`, `H_q` | `profileVolume α`, `layerDensity α`, `layerInverse α`, `savedMass α q` |
| `ρ_x`, `R`, `q(x)` | `l1Dist x z`, `radius a z`, `interiorCount a x` |

The Lean proof also uses the following names.

- `nd v w` is `∑ᵢ |v i - w i|` as a natural number, and `reg lo hi` is the box `∏ᵢ [lo i, hi i)`.
- `outer U X` is the set of vertices of `U` outside `X` that are adjacent to `X`.
- For a coordinate `a`, `lay N a h` counts the vertices with `v a = 0` and coordinate sum at most
  `h`. `ray N a h` counts the points with coordinate sum at most `h` when coordinate `a` has no upper
  bound. For `h < N a` these are `L_n(h)` and `C_n(h)` (`layerCount_eq_lay`, `ballCount_eq_ray`
  [Density]).
- `Setting L N s a z g M F α` [Setting] collects `L ≤ atTop`, the hypotheses on the scaled boxes and
  on the budget, and the convergence of the side ratios to `α` along the filter `L`. The
  classification takes `L = atTop` and assumes in addition `d ≥ 2` and that a legal escaping sequence
  exists.

## Where the route differs

- **Filters instead of subsequences.** The lemmas on limits are stated along a filter finer than
  `atTop`. Where the written proof extracts a subsequence, Lean usually takes an ultrafilter. Along it
  the side ratios converge in `[0, ∞]` and the bounded saved measures converge weakly.
- **Log-concavity instead of Brunn–Minkowski.** The strict monotonicity of `V / A` comes from the
  log-concavity of the integer counts `C_n(h)` in `h`, proved by convolution with intervals.
- **A self-contained isoperimetric bound.** The theorem of Moghadam and of Bollobás and Leader is not
  used. Lean compresses a set in planes that contain a fixed long coordinate. The result is weaker
  than the sharp theorem by a shift of the radius by `2 (d - 1)`, which has no effect in the limit.
- **Median cuts instead of centered compression.** A set away from both ends of a coordinate is cut
  at a median, so the balance of the parts needs no compression.
- **Doubling radii instead of inverse functions.** The functions `r_U` and `j_U` are not defined.
  The time estimates run over radii `2^j h₀`.
- **No placement measure in space and time.** The prices of atoms are bounded on the finite boxes and
  added there, before the limit.
- **Points instead of rectangles.** The local bound is proved for windows around single points. A grid
  of such windows covers the box.
- **A comparison of masses instead of a metric for weak convergence** in the diagonal argument.
- **Summed growth instead of the recurrence (14)** in the cone.

## Conventions and preliminary remarks

| written step | Lean |
|---|---|
| `B_{t+1} = N[B_t] \ D_t`; burnt sets increase | `mem_burning_succ` and, for legal strategies, `IsLegal.not_burning` give the formula, and `burning_mono` gives the persistence [Process] |
| a vertex burnt at time `t` has distance at most `t` | `nd_le_of_mem_burning` [Process] |
| a path that misses the defences carries the fire | `burning_step` [Process] for one edge, applied along the paths in `card_blocked_le` [Process] and `translate_count` [Burn] |
| graph distance equals norm distance | **replaced.** `nd` is defined as the sum of the coordinate differences (`nd_cast` [Process]). The graph distance itself is not used. |
| `R > 0`, attained at corners | `radius_eq`, `farCorner_isCorner`, `l1Dist_le_radius`, `radius_pos` [Profiles] |
| equality in the distance bound exactly at farthest corners | **replaced.** Not needed: that a maximizer sits at a corner follows from `q(x) = 0` (`isCorner_of_interiorCount` [Profiles]) |
| at most `C M` placements through time `L n` | `Setting.supply`, `Setting.defended_le` [Setting], with the bound `(F u + ε) M` through `⌊u n⌋` for every `u ≥ 0` and `ε > 0` |
| the allowance through time `o(n)` is `o(M)` | `BudgetLimit.prefix_small` [Realize] |

## Section 1. Volume and boundary scales

| written step | Lean |
|---|---|
| `p_U`, `r_U`, `j_U` and their monotonicity | **replaced** by `cutVol lo hi h`, the volume `∏ᵢ min(h, side i)` at natural radii `h`, with `cutVol_mono`, `cutVol_two_mul`, `cutVol_eq_card` [Stage] |
| estimate (1) | **replaced** by `cutVol_two_mul` [Stage]: doubling the radius multiplies the volume by at most `2^d`. The sums over radii in `fall` and `climb` [Stage] are geometric because the radii double. |
| existence of the first scale | `exists_scale`, `firstScale_isLeast`, `scale_spec` [Scale] |
| `V_n(T) = T M`, `T → ∞`, `T = o(n)`, `P = o(W)` | `scale_volume`, `scale_tendsto`, `scale_isLittleO`, `scale_product_small` [Scale] |
| subsequential side limits | `first_scale_and_ratio_subsequence` [Scale], and `exists_ratios` [Constant] along an ultrafilter |
| all macroscopic sides have infinite ratio | `ratio_macroscopic` [Scale] |
| at least two infinite limits | `ratio_second` [Scale] |
| estimate (2) | **replaced** by `Setting.volume_lower` [Setting]: for a macroscopic coordinate `i₀`, a fixed `K ≥ 1` and all large `n`, one has `h K M ≤ V_n(h)` for all `K T ≤ h ≤ N_{i₀}`. The upper bound `V_n(h) ≤ K^d T M` for `0 ≤ h ≤ K T` is `Setting.volume_upper` [Setting]. |
| patches have comparable volumes | `boxVolume_le_cutVol`, `cutVol_le_boxVolume` [Setting] |

## Section 2. Corner counts and strict efficiency

| written step | Lean |
|---|---|
| continuity of the truncated simplex volumes in radius and cutoffs | **replaced.** Continuity in the cutoffs is not used. The continuity of `A` is part of `NiceDensity`, and `density_facts` [Density] proves it by a Lipschitz estimate on each interval `[0, R]`. Surjectivity of `A` follows from it afterwards. `continuousOn_of_strictMonoOn_surjOn` [Density] is used for `savedMass`. |
| `V(r) = c⁻¹ ∫ Φ` and `A(r) = c⁻¹ Φ(r)` | **replaced.** `density_facts` [Density] shows that `A` on `[0, ∞)` is the volume function with the ratio of an infinite side set to zero. The integral is replaced by the bounds `(q-p) A(p) ≤ V(q) - V(p) ≤ (q-p) A(q)` for `0 ≤ p ≤ q`, obtained from `sum_limit_lower` and `sum_limit_upper` [Density]. |
| `A` and `V` are continuous strictly increasing bijections of `[0, ∞)` | for `A`: `layer_density_bijection` [Density]. For `V`: `NiceDensity.volume_continuousOn`, `NiceDensity.volume_strictMonoOn`, `NiceDensity.volume_unbounded` [Density] |
| limits (3) | `ballCount_tendsto` [Volume] for balls, by unit cells and dominated convergence, and `countLimits_of_ratios` [Density] for `lay` and `ray` in a macroscopic coordinate |
| unique completion of a layer point | `layerCount_eq_lay` [Density] |
| layers are nondecreasing up to `N_(1) - 1` | `lay_mono` [Counts] together with `layerCount_eq_lay` [Density], for every coordinate `a` and `h < N a` |
| balls and spheres around a centre with `q` interior coordinates | **replaced** by the two of the four bounds that are used, for a centre that is an endpoint outside `J`, `q = \|J\|` and `h < N a`: `card_sphere_le` (sphere at most `2^q lay(h)`) and, if also `q ≤ h` and there is room for `h` steps on both sides in `J`, `le_card_ball` (ball at least `2^q ray(h-q)`) [Spheres] |
| `H_q` is an increasing homeomorphism, `G_q` its inverse | `NiceDensity.savedMass_strictMonoOn`, `NiceDensity.savedMass_surjOn`, `NiceDensity.savedMass_continuousOn`, `NiceDensity.exists_radius` [Density]. `G_q` gets no name of its own. |
| `φ` strictly increasing, by Brunn–Minkowski | **replaced** by `LogConc.conv`, `ballCount_logConc`, `ray_mul_lay` [Density]. In the limit they give the field `ratio` of `NiceDensity` [Counts], that is `V(r) A(r') < V(r') A(r)` for `0 < r < r'`. |
| estimate (4) | `NiceDensity.savedMass_lt_mul`, `NiceDensity.savedMass_le_mul`, `NiceDensity.savedMass_small` [Density] |
| `∑ H_{q_i}(b_i) ≤ H_0(B)` and its case of equality | **replaced** by bounds with the available budget `F(R)`, which can exceed the sum `B` of the costs. For `NiceDensity α` and `F(R) ≥ 0`, `profile_mass_le` bounds the mass of a measure in `deadlineProfiles` by `H_0(F(R))`. For `F(R) > 0` and `F` nondecreasing on `[0, ∞)`, `profile_extremal` treats equality with `H_0(F(R))` [Profiles]. |

## Section 3. Growth and erosion

| written step | Lean |
|---|---|
| the cut estimate with `c_d` | `cut_outer`, `cut_inner` [Cut], from `card_blocked_le` [Process] and `cut_core` [Cut]. If `2\|A\|` is at most the volume at radius `h ≥ 1`, then `\|A\| ≤ d 2^(d+1) h` times the outer, respectively inner, boundary of `A`. |
| the two time estimates | **replaced** by `climb_stage`, `climb`, `fall_stage`, `fall` [Stage]: through the radii `h₀, 2 h₀, …, 2^J h₀` a count passes between half the volumes at the extreme radii in at most `2^(e+2) c 2^J h₀` steps, if the loss to defences per step is small against the volumes (hypothesis `hG`). For boxes `e = d`, and `c` is the constant `cutConst d`. |
| growth and erosion in the patch `U` | `burning_outer_le`, `unburnt_inner_le`, `patch_burn` [Stage], `Setting.patch_time` [Burn] |
| the cover of `Q_n` by translates of `U` | **replaced** by `translate_count` [Burn]: every vertex is reached from the patch by a displacement whose coordinates are multiples of the patch radius, with at most `(2K+1)^d` displacements |
| estimate (5) | `Setting.burn_most` [Burn] |

## Section 4. Sharp local boundary bound

| written step | Lean |
|---|---|
| the isoperimetric theorem for products of paths | **replaced.** `rank2_neighbour_lt` [Iso2D] is the two-dimensional statement for a path times a ray. `squash_neighbour`, `card_squash`, `total_squash_lt` [Iso] transfer it to compressions in `d ≥ 2` dimensions. |
| the one-sided bound (6) | **replaced** by `one_sided` [Iso]: for a nonempty finite `X` in the product with one ray, there is an `h` with `\|X\| ≤ ray(h + 2(d-1))` and at least `lay(h)` outer neighbours. `iso_reg` [Iso] is the same for a subset of a box that misses one of the two faces in coordinate `a`. |
| centered compression, `β ≥ ∑ b_n(k_ε)` in (7) | **replaced** by cuts at medians: `exists_median`, `outer_split` [IsoLimit]. The boundaries of the two parts, each inside its own half, add up to at most the boundary of `X`. |
| the balance of the parts in (7) | **replaced** by `slice_le_outer` [IsoLimit]: for a set that misses the upper face in a coordinate, a hyperplane section in that coordinate has at most as many points as the outer boundary, so the two parts at a median differ from one half by at most that number |
| the uniform consequence (8) | `Setting.iso_limit` [IsoLimit], by induction on `J` from `Setting.iso_limit_zero` [IsoLimit]. For fixed `θ > 0`, `r > 0` and `ε > 0` there is `δ > 0` such that, for large `n`, a set of at least `(2^q V(r) - δ) T M` points has at least `(2^q A(r) - ε) M` outer neighbours. This holds uniformly for boxes with sides between `min(N_i, ⌊θ n⌋)` and `N_i`, and for sets that miss one end of a fixed macroscopic coordinate and stay `⌊θ n⌋` away from both ends in the `q` coordinates of `J`. |

## Section 5. The local bound with a deadline

| written step | Lean |
|---|---|
| rectangles `K` and patches `P(e)` | **replaced** by `window N a x n w` around one point `x`, with `window_eq`, `Setting.window_sides`, `win_side_mono` [Local] |
| distances in `P(η)` | `Setting.window_near` [Local] |
| neighbours of `P_{j+1}` lie in `P_j` | `window_step` [Local] |
| recurrence (10) | `unburnt_window_step` [Local] |
| the phase up to `j₁` | `Setting.crude_phase` [CrudePhase] |
| the embedding into `Γ_J` and (11) | **replaced.** `Setting.local_bound` [LocalBound] applies `Setting.iso_limit` in the whole box `reg 0 (N n)` to a set `Z` of unburnt vertices. `Z` lies in the window of width `2ηn` around `x`, which gives the required distances from the faces of the box. In a coordinate outside `J` no reflection of the whole box is needed, because `iso_reg` [Iso] allows either face. |
| estimate (9) | `Setting.local_bound` [LocalBound], for windows around single points of the limiting box |
| `\|E_n\| = O(P)` | `Setting.saved_bounded` [Grid] |

## Section 6. Identifying the limiting measures

| written step | Lean |
|---|---|
| weak compactness of the savings | `Setting.exists_limit` [Necessity], along an ultrafilter |
| the space-time measures `σ_n` and the bound `σ([0,r] × K_*) ≤ F(r)` | **replaced** by counts of defended vertices in windows, bounded with `Setting.defended_le` [Setting] |
| the support in `Q` | `Setting.limit_support` [LimitMeasure] |
| the portmanteau step | `Setting.ball_le_window` [LimitMeasure]: up to `ε T M`, a window contains as many saved vertices as the limit mass of a smaller closed ball requires |
| (9) in the limit | `Setting.cost_core` [LimitMeasure] |
| estimate (12) | `Setting.atom_cost` [Necessity]: if `b ≥ 0` and `H_{q(x)}(b)` is below the mass of the limit at `x`, then for all small `η > 0`, eventually along `L`, more than `b M` vertices of the window of width `2ηn` around `x` are defended by turn `⌊(ρ_x + (3d + 2)η) n⌋` |
| no diffuse savings | `Setting.grid_price`, `Setting.no_diffuse` [Grid]. The overlap bound is `9^d` instead of `3^m`. The set of points without an atom of the limit gets mass zero directly, so atoms of the placement measure are not removed first. |
| the budget inequality (13) | `Setting.finite_budget` [Necessity] for finitely many atoms, and `Setting.limit_mem_profiles` [Necessity] for the whole limit |
| total mass at most `H_0(F(R))` and the case of equality | `profile_mass_le`, `profile_extremal` (for `F(R) > 0`) [Profiles], `Setting.upper_bound` [Profile] |

## Section 7. Realizing all the profiles

| written step | Lean |
|---|---|
| copying a prefix preserves escape | `burning_congr`, `repair_eq_of_legal` [Process], `Extends.escaping` [Sufficiency] |
| the prefix alone gives the zero measure | **replaced.** `realize_finite` [Realize] for the empty list gives a strategy that, for all large `n`, defends only vertices of the prefix. `Setting.finite_good` [Sufficiency] for the empty list gives, for each `ε > 0`, an extension of the prefix that saves at most `ε T M` vertices for all large `n`, and the diagonal choice in `Setting.realize_profile` [Profile] gives the zero limit. |
| centres, radii, `\|Σ_i\|/M → b_i` and `\|O_i\|/P → H_{q_i}(b_i)` | **replaced** by the bounds that are used, in `realize_finite` [Realize]: eventually `\|Σ_i\| ≤ (b_i + ε) M` and `\|O_i\| ≥ (H_{q_i}(b_i) - ε) T M` |
| the balls are disjoint | **replaced.** Not needed: `Setting.finite_good` [Sufficiency] bounds the savings in the window of each centre from below. |
| the schedule by deadlines | `exists_rank`, `exists_schedule` [Realize], made legal by `repair`, `repair_legal` [Process] |
| spheres confine the fire, balls are saved | `realize_one` [Realize] |
| joint limits of the constructed strategies | `Setting.atom_le`, `Setting.finite_good` [Sufficiency] |
| scaling by `j/(j+1)`, the metric and the diagonal choice | **replaced** by `Setting.realize_profile` [Profile]. The same kind of diagonal choice is made with the bounds of `Setting.finite_good`. A limit then has at least the prescribed mass at each atom and at most the prescribed total mass (`Setting.mass_tendsto` [Sufficiency]), so it is the prescribed measure. |
| a farthest corner attains the bound | `exists_max_profile` [Profile]: some deadline profile has mass `H_0(F(R))`. Its proof takes `farCorner` [Profiles]. |
| the general law | `saving_profile_classification` [Profile] |

## Section 8. Constant strength

| written step | Lean |
|---|---|
| the cone and its range `l_n → ∞` | `cone` [Cone], `Fits` [ConeFire], `eventually_fits` [Escape]: for each fixed `l` the cone fits through norm `l` for all large `n` |
| recurrence (14) with `Y_t` | **replaced** by the summed form: `Fits.card_up_le`, `Fits.sum_wall_le`, `Fits.coneMass_le` [ConeFire]. The number `coneMass` is one plus all excesses of the earlier layers minus `k t`, and it is at most the number of burning vertices in layer `t`. |
| the minimum excess is nondecreasing | `exists_subset_excess` [Expansion] |
| estimate (15) | `card_plus_singleton` gives the equality for one point. `card_plus_inter_le`, `card_plus_pair` and `card_plus_triple` give the overlap bound and the bounds for two and three points, and `excess_one` and `excess_three` give the lower bounds for sets of at least one and at least three points [Expansion]. |
| `k ≤ B(B-1)/2`, `ξ₂(4) ≥ 4`, `ξ₂(7) ≥ 5` | `tri_excess`, `tri_excess_values` [Expansion] |
| `ξ₃(5) ≥ 7` | **replaced** by `excess_four` [Expansion]: at least seven points in dimension four, counted on a layer, have excess at least seven. The case `d = f = 4` has `m_2 ≥ Δ - 1 = 7`, so this is enough. |
| estimate (16) | **replaced** by `card_plus_enc_le` [Cone]. The expansion facts are proved for points with labels, and the label is the sign pattern. So a sum over classes is not needed, and neither is the projection to `d - 1` coordinates. |
| estimate (17) | `units_cancel`, `up_first_layer` [Cone] |
| estimate (18) | `excess_two_labels` [Expansion], `up_radius_two` [Cone] |
| the four cases for `t₀` and `x₀` | **replaced** by `up_large` [ConeFire]: for `d ≥ 3`, except when `d = f = 3`, a set of at least `Δ - 1` points in a layer has excess at least `Δ - 1`. In all these cases growth starts at turn two. For `d = f = 3`, `Fits.coneMass_grow` [ConeFire] obtains `coneMass ≥ 7` at turn three from `up_radius_two` [Cone] and uses `up_dim_three` [Cone] from then on. |
| `m_t ≥ t - 1` | **replaced** by `coneMass ≥ t - 1` for the summed lower bound `coneMass`: `Fits.coneMass_grow` [ConeFire], for `d ≥ 3`, `k = d + f - 2` and `2 ≤ t ≤ l` |
| estimate (19) | `Fits.burning_quadratic` [ConeFire], for `2 ≤ t ≤ l` |
| `V_n(r)/r² ≥ γ²` by concavity | **replaced** by `truncated_volume_ge` [Escape]: if `K ≤ h`, every side is at least `K` and `K N_i² ≤ W` for all `i`, then the volume at radius `h` is `W` or at least `K h²`. The proof counts the sides that are longer than `h`. |
| continuation until half of the box burns | `quadratic_growth`, `uniform_growth` [Escape] |
| every sequence escapes | `constant_escaping` [Escape] |
| the budget hypothesis with `F(r) = k r` | `constant_budget` [Escape] |
| `S_n/(T n) → H_0(kR)` | `Setting.max_tendsto` [Constant] |
| the first crossing `h_n` | `Setting.first_layer` [Constant] |
| the statement without convergent ratios, and the single corner | `constant_strength_escape_and_optimum` [Constant], along ultrafilters |

## Section 9. The next strengths

| written step | Lean |
|---|---|
| degrees of the ignition and its neighbour | `card_nbrs_le` [NextStrength], as an upper bound for both. `card_nbrs_off_le` [NextStrength] bounds only the neighbours that agree with the vertex in coordinate `i`, for `plan_line`. |
| one burn for `k ≥ Δ` | `plan_one` [NextStrength] |
| two burns for `f ≥ 1`, `k = Δ - 1` | `plan_two` [NextStrength]. At least two vertices burn by `Fits.coneMass_one`, `Fits.coneMass_le`, `Fits.fireLayer_zero` and `Fits.sum_fire_le` [ConeFire]. |
| `f = 0`, `k = d - 1`: at least `l + 1` burns | `Fits.fire_persists`, `Fits.burning_lower` [ConeFire] |
| the plan straight across a shortest side | `plan_line` [NextStrength], for any coordinate |
| legality of these plans | **replaced** by `repair_legal` [Process] and `burning_repair_subset` [NextStrength]. Placements that would be illegal are skipped, so it is not shown that the neighbours are distinct at different turns. |
| the exact formulas | `maxSaved_add_le`, `le_maxSaved_add`, `exact_next_strengths` [NextStrength] |

## Section 10. The slab

| written step | Lean |
|---|---|
| formulas (20) | `lay_slab`, `ray_slab` [SlabCounts], for `h < n`, multiplied by `2` and `6` to stay in the natural numbers |
| scaled limits of the counts and bracketing, for `c > 0`, `c = ∞` and `c = 0` separately | **replaced** by one argument that does not separate these cases, for fixed `b > 0` and positive `w_n → ∞` with `w_n = o(n)`. `slabRadius_spec` solves the continuous equation, `lay_slab_bounds` and `ray_slab_bounds` compare the counts with the continuous sizes, `slab_firstLayer` places `h_n` within two of the continuous radius, and `slab_ball_asymptotic` gives the asymptotic size [SlabCounts]. |
| the two expressions agree at `√(2b)` | `slabLambda_of_ge` [SlabCounts] |
| `S_n ∼ b² n²/(2w)` if `c_n → 0`, and the thick range | `slab_thin` and `slab_thick` [SlabCounts] simplify `n^(3/2) Λ_b(c_n)` in the two ranges. `slab_crossover` [Slab] combines them with its first part, which gives the statements for `S_n`. |
| the function is not a power | `slabLambda_not_power` [SlabCounts] |
| the slab theorem | `slab_crossover` [Slab] |

## Section 11. Finite checks

The computations of `verify.py` illustrate the written proof, which uses none of them. They are not
formalized, and no Lean theorem refers to them.
