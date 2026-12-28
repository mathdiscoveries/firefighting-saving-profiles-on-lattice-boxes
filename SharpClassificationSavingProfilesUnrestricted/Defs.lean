/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Definitions

The boxes, the firefighting process, the first scale, the limit functions and the measures that
the theorems of this package use.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

/-! ## 1. Boxes and the firefighting process -/

/-- A vertex of a `d`-dimensional box, given by its `d` natural-number coordinates. -/
abbrev Vertex (d : ℕ) : Type := Fin d → ℕ

/-- The box `∏ᵢ {0, …, Nᵢ - 1}` as a finite set of vertices. -/
def box {d : ℕ} (N : Fin d → ℕ) : Finset (Vertex d) :=
  Fintype.piFinset fun i => Finset.range (N i)

/-- Two vertices are adjacent when they differ by one in a single coordinate and are equal in
every other coordinate. -/
def Adj {d : ℕ} (v w : Vertex d) : Prop :=
  ∃ i, (v i + 1 = w i ∨ w i + 1 = v i) ∧ ∀ j, j ≠ i → v j = w j

/-- A plan of placements: `σ t` is the set of vertices defended on turn `t`. -/
abbrev Strategy (d : ℕ) : Type := ℕ → Finset (Vertex d)

/-- All vertices defended on the turns `0, …, t`. -/
def defended {d : ℕ} (σ : Strategy d) (t : ℕ) : Finset (Vertex d) :=
  (Finset.range (t + 1)).biUnion σ

/-- The burning set `B_t` after `t` spreads. Only `s` burns at first. In the spread that ends
turn `t`, every vertex of the box that is adjacent to `B_t` and was not defended on the turns
`0, …, t` catches fire, and burning vertices keep burning. -/
noncomputable def burning {d : ℕ} (N : Fin d → ℕ) (s : Vertex d) (σ : Strategy d) :
    ℕ → Finset (Vertex d)
  | 0 => {s}
  | t + 1 => burning N s σ t ∪
      (box N).filter fun w => w ∉ defended σ t ∧ ∃ v ∈ burning N s σ t, Adj v w

/-- A strategy is legal for the allowances `g` when on every turn `t` it defends at most `g t`
vertices, all in the box, none of them burning after `t` spreads and none defended earlier.
The allowance `g t` is for turn `t` alone, so unused capacity expires. -/
structure IsLegal {d : ℕ} (N : Fin d → ℕ) (s : Vertex d) (g : ℕ → ℕ) (σ : Strategy d) :
    Prop where
  card_le : ∀ t, (σ t).card ≤ g t
  subset_box : ∀ t, σ t ⊆ box N
  unburnt : ∀ t, ∀ v ∈ σ t, v ∉ burning N s σ t
  undefended : ∀ t, ∀ t' < t, ∀ v ∈ σ t, v ∉ σ t'

/-- The set `E` of all vertices of the box that never burn, defended vertices included. -/
noncomputable def saved {d : ℕ} (N : Fin d → ℕ) (s : Vertex d) (σ : Strategy d) :
    Finset (Vertex d) :=
  (box N).filter fun v => ∀ t, v ∉ burning N s σ t

/-- The maximum number `S` of saved vertices over all legal strategies. The set of attained
values is nonempty, because defending nothing is legal, and it is bounded by the size of the box,
so its supremum in `ℕ` is a maximum. -/
noncomputable def maxSaved {d : ℕ} (N : Fin d → ℕ) (s : Vertex d) (g : ℕ → ℕ) : ℕ :=
  sSup {m : ℕ | ∃ σ : Strategy d, IsLegal N s g σ ∧ (saved N s σ).card = m}

/-! ## 2. Sequences of boxes and their limits

Sequences are indexed by `n : ℕ`. Every hypothesis at a single index is asked only for `1 ≤ n`,
so the term at `n = 0` plays no part. -/

/-- The Manhattan distance `‖x - y‖₁` on `ℝ^d`. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i, |x i - y i|

/-- The boxes have positive sides `N n i` with `N n i / n → a i`, at least one limit `a i` is
positive, and the ignition `s n` lies in the box with `s n / n → z`. The macroscopic coordinates
are those with `0 < a i`. They may stand in any positions, so no permutation is needed. -/
structure ScaledBoxes {d : ℕ} (N : ℕ → Fin d → ℕ) (s : ℕ → Vertex d) (a z : Fin d → ℝ) :
    Prop where
  side_pos : ∀ n, 1 ≤ n → ∀ i, 0 < N n i
  side_tendsto : ∀ i, Tendsto (fun n : ℕ => (N n i : ℝ) / n) atTop (𝓝 (a i))
  macroscopic : ∃ i, 0 < a i
  ignition_mem : ∀ n, 1 ≤ n → s n ∈ box (N n)
  ignition_tendsto : ∀ i, Tendsto (fun n : ℕ => (s n i : ℝ) / n) atTop (𝓝 (z i))

/-- The budget scale `M n` is positive and tends to infinity with `n M n = o(|Q_n|)`, and the
allowances through turn `⌊u n⌋`, divided by `M n`, tend to `F u` for every `u ≥ 0`, where `F` is
continuous and nondecreasing on `[0, ∞)` with `F 0 = 0`. -/
structure BudgetLimit {d : ℕ} (N : ℕ → Fin d → ℕ) (g : ℕ → ℕ → ℕ) (M : ℕ → ℝ) (F : ℝ → ℝ) :
    Prop where
  scale_pos : ∀ n, 1 ≤ n → 0 < M n
  scale_tendsto : Tendsto M atTop atTop
  scale_small : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ)
  supply_tendsto : ∀ u : ℝ, 0 ≤ u →
    Tendsto (fun n : ℕ => (∑ t ∈ Finset.range (⌊u * n⌋₊ + 1), (g n t : ℝ)) / M n) atTop (𝓝 (F u))
  limit_continuous : ContinuousOn F (Set.Ici 0)
  limit_monotone : MonotoneOn F (Set.Ici 0)
  limit_zero : F 0 = 0

/-- The volume `V_n(t) = ∏ᵢ min(t, Nᵢ)`. -/
noncomputable def boxVolume {d : ℕ} (N : Fin d → ℕ) (t : ℝ) : ℝ := ∏ i, min t (N i : ℝ)

/-- The first scale `T`: the infimum of the solutions `t ≥ 1` of `V(t) / t = M`. The theorem
`first_scale_and_ratio_subsequence` states that it is the smallest solution for all large `n`. -/
noncomputable def firstScale {d : ℕ} (N : Fin d → ℕ) (M : ℝ) : ℝ :=
  sInf {t : ℝ | 1 ≤ t ∧ boxVolume N t / t = M}

/-- The ratios `N n i / T_n` tend to `α i ∈ [0, ∞]` for every `i`, where `T_n` is the first scale
for `N n` and `M n`. -/
def SideRatios {d : ℕ} (N : ℕ → Fin d → ℕ) (M : ℕ → ℝ) (α : Fin d → ℝ≥0∞) : Prop :=
  ∀ i, Tendsto (fun n => ENNReal.ofReal ((N n i : ℝ) / firstScale (N n) (M n))) atTop (𝓝 (α i))

/-! ## 3. The limit functions -/

/-- The function `V(r)`. With `I = {i : 0 < α i}`, it is the Lebesgue volume of the set of all
`y ∈ [0, ∞)^I` with `y i ≤ α i` for each `i` and `∑ᵢ y i ≤ r`, divided by
`∏_{i ∈ I} min(1, α i)`. An infinite `α i` imposes no bound on `y i`. The set is bounded, so its
volume is a real number, and every factor of the divisor is positive and at most `1`. -/
noncomputable def profileVolume {d : ℕ} (α : Fin d → ℝ≥0∞) (r : ℝ) : ℝ :=
  (volume {y : {i : Fin d // 0 < α i} → ℝ |
      (∀ i, 0 ≤ y i ∧ ENNReal.ofReal (y i) ≤ α i) ∧ ∑ i, y i ≤ r}).toReal /
    ∏ i : {i : Fin d // 0 < α i}, (min 1 (α i)).toReal

/-- The function `A(r) = V'(r)` for `r ≥ 0`. The derivative is taken within `[0, ∞)`, so at
`r = 0` it is the right derivative. -/
noncomputable def layerDensity {d : ℕ} (α : Fin d → ℝ≥0∞) (r : ℝ) : ℝ :=
  derivWithin (profileVolume α) (Set.Ici 0) r

/-- A choice of inverse of `A` on `[0, ∞)`. When `A` is a bijection of `[0, ∞)` onto itself and
`b ≥ 0`, this is the unique `r ≥ 0` with `A(r) = b`. -/
noncomputable def layerInverse {d : ℕ} (α : Fin d → ℝ≥0∞) (b : ℝ) : ℝ :=
  Function.invFunOn (layerDensity α) (Set.Ici 0) b

/-- The function `H_q(b) = 2^q V(A⁻¹(b / 2^q))`. -/
noncomputable def savedMass {d : ℕ} (α : Fin d → ℝ≥0∞) (q : ℕ) (b : ℝ) : ℝ :=
  2 ^ q * profileVolume α (layerInverse α (b / 2 ^ q))

/-- The number `q(x)` of coordinates with `0 < x i < a i`. For a point `x` of the limiting box
only macroscopic coordinates can count. -/
noncomputable def interiorCount {d : ℕ} (a x : Fin d → ℝ) : ℕ :=
  (Finset.univ.filter fun i => 0 < x i ∧ x i < a i).card

/-- The radius `R`, the largest Manhattan distance from `z` to a point of the limiting box
`∏ᵢ [0, a i]`. For `a ≥ 0` the box is nonempty and compact, so the supremum is a maximum. -/
noncomputable def radius {d : ℕ} (a z : Fin d → ℝ) : ℝ :=
  sSup ((fun x => l1Dist x z) '' Set.Icc 0 a)

/-- A corner of the limiting box has each coordinate equal to `0` or `a i`. -/
def IsCorner {d : ℕ} (a x : Fin d → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = a i

/-! ## 4. Strategy sequences and saving profiles -/

/-- A sequence of strategies, one for each `n ≥ 1`, that is legal for the allowances `g n`. -/
def LegalSequence {d : ℕ} (N : ℕ → Fin d → ℕ) (s : ℕ → Vertex d) (g : ℕ → ℕ → ℕ)
    (σ : ℕ → Strategy d) : Prop :=
  ∀ n, 1 ≤ n → IsLegal (N n) (s n) (g n) (σ n)

/-- The sequence is escaping: there are turns `u n = o(n)` with `|B_{u n}| / (T_n M n) → ∞`. -/
def Escaping {d : ℕ} (N : ℕ → Fin d → ℕ) (s : ℕ → Vertex d) (M : ℕ → ℝ)
    (σ : ℕ → Strategy d) : Prop :=
  ∃ u : ℕ → ℕ, (fun n => (u n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
    Tendsto (fun n => ((burning (N n) (s n) (σ n) (u n)).card : ℝ) /
      (firstScale (N n) (M n) * M n)) atTop atTop

/-- The normalized counting measure `(T M)⁻¹ ∑_{v ∈ E} δ_{v / n}` of the saved vertices on `ℝ^d`,
where `T` is the first scale for `N` and `M`. -/
noncomputable def savedMeasure {d : ℕ} (N : Fin d → ℕ) (s : Vertex d) (σ : Strategy d)
    (n : ℕ) (M : ℝ) : Measure (Fin d → ℝ) :=
  ENNReal.ofReal (firstScale N M * M)⁻¹ •
    ∑ v ∈ saved N s σ, Measure.dirac fun i => (v i : ℝ) / n

/-- Weak convergence of measures on `ℝ^d` to a finite measure: the integrals of every bounded
continuous real function converge. -/
def WeaklyConverges {d : ℕ} (μs : ℕ → Measure (Fin d → ℝ)) (μ : Measure (Fin d → ℝ)) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ h : (Fin d → ℝ) →ᵇ ℝ, Tendsto (fun j => ∫ x, h x ∂μs j) atTop (𝓝 (∫ x, h x ∂μ))

/-- The set of all weak subsequential limits of the normalized saved measures over all legal
escaping sequences. -/
def escapingLimits {d : ℕ} (N : ℕ → Fin d → ℕ) (s : ℕ → Vertex d) (g : ℕ → ℕ → ℕ)
    (M : ℕ → ℝ) : Set (Measure (Fin d → ℝ)) :=
  {μ | ∃ σ : ℕ → Strategy d, LegalSequence N s g σ ∧ Escaping N s M σ ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      WeaklyConverges (fun j => savedMeasure (N (φ j)) (s (φ j)) (σ (φ j)) (φ j) (M (φ j))) μ}

/-- The atomic measures `∑_{x ∈ X} H_{q(x)}(b x) δ_x`, where `X` is a finite or countably infinite
set of points of the limiting box, every `b x` with `x ∈ X` is positive, and for every `r ≥ 0` the
costs `b x` of the points `x ∈ X` with `‖x - z‖₁ ≤ r` add up to at most `F r`. The empty set `X`
gives the zero measure. The sums of costs are taken in `[0, ∞]`, so they always have a value. -/
def deadlineProfiles {d : ℕ} (a z : Fin d → ℝ) (α : Fin d → ℝ≥0∞) (F : ℝ → ℝ) :
    Set (Measure (Fin d → ℝ)) :=
  {μ | ∃ (X : Set (Fin d → ℝ)) (b : (Fin d → ℝ) → ℝ),
    X.Countable ∧ X ⊆ Set.Icc 0 a ∧ (∀ x ∈ X, 0 < b x) ∧
    (∀ r : ℝ, 0 ≤ r →
      ∑' x : {x // x ∈ X ∧ l1Dist x z ≤ r}, ENNReal.ofReal (b x) ≤ ENNReal.ofReal (F r)) ∧
    μ = Measure.sum fun x : X =>
      ENNReal.ofReal (savedMass α (interiorCount a x) (b x)) • Measure.dirac (x : Fin d → ℝ)}

/-! ## 5. Constant strength, corner layers and slabs -/

/-- The coordinates in which the distances `s n i` and `N n i - 1 - s n i` from the ignition to
both endpoints tend to infinity. For `s n` in the box, `s n i ≤ N n i - 1`, so no subtraction is
cut off at `0`. -/
noncomputable def freeCoordinates {d : ℕ} (N : ℕ → Fin d → ℕ) (s : ℕ → Vertex d) :
    Finset (Fin d) :=
  Finset.univ.filter fun i =>
    Tendsto (fun n => min (s n i) (N n i - 1 - s n i)) atTop atTop

/-- The number of vertices of the box with coordinate sum exactly `h`. -/
def layerCount {d : ℕ} (N : Fin d → ℕ) (h : ℕ) : ℕ :=
  ((box N).filter fun v => ∑ i, v i = h).card

/-- The number of vertices of the box with coordinate sum at most `h`. -/
def ballCount {d : ℕ} (N : Fin d → ℕ) (h : ℕ) : ℕ :=
  ((box N).filter fun v => ∑ i, v i ≤ h).card

/-- The smallest natural number `h` whose layer has at least `b` vertices. If there is none,
the value is `0`. -/
noncomputable def firstLayer {d : ℕ} (N : Fin d → ℕ) (b : ℝ) : ℕ :=
  sInf {h : ℕ | b ≤ (layerCount N h : ℝ)}

/-- The transition function of the slab: `Λ_b(c) = b² / (2c) + c³ / 24` for `c ≤ √(2b)`, and
`Λ_b(c) = (√2 / 3) b^(3/2)` for larger `c`. It is used for `c > 0`. The two expressions agree at
`c = √(2b)`. -/
noncomputable def slabLambda (b c : ℝ) : ℝ :=
  if c ≤ √(2 * b) then b ^ 2 / (2 * c) + c ^ 3 / 24 else √2 / 3 * b ^ (3 / 2 : ℝ)

end SharpClassificationSavingProfilesUnrestricted
