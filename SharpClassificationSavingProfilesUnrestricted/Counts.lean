/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Scale

/-!
# Corner counts

The two counting functions that the proofs compare with: `lay N a h` counts the vertices of the
face `v a = 0` with coordinate sum at most `h`, which is the size of the layer of sum `h` when
coordinate `a` has no upper end, and `ray N a h` is the size of the corresponding corner ball.
The structures `NiceDensity` and `CountLimits` collect what later modules use about the limit
functions. Both are proved in `Density`.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

/-- The number of vertices of the box with `v a = 0` and coordinate sum at most `h`. -/
def lay (N : Fin d → ℕ) (a : Fin d) (h : ℕ) : ℕ := ballCount (Function.update N a 1) h

/-- The number of vertices with coordinate sum at most `h` when coordinate `a` is unbounded and
every other coordinate `i` stays below `N i`. -/
def ray (N : Fin d → ℕ) (a : Fin d) (h : ℕ) : ℕ := ∑ u ∈ Finset.range (h + 1), lay N a u

theorem ballCount_mono (N : Fin d → ℕ) : Monotone (ballCount N) := fun _ _ hab =>
  Finset.card_le_card fun _ hv => by
    rw [Finset.mem_filter] at *
    exact ⟨hv.1, hv.2.trans hab⟩

theorem ballCount_mono_side {N N' : Fin d → ℕ} (h : ∀ i, N i ≤ N' i) (k : ℕ) :
    ballCount N k ≤ ballCount N' k :=
  Finset.card_le_card fun v hv => by
    rw [Finset.mem_filter, mem_box] at *
    exact ⟨fun i => (hv.1 i).trans_le (h i), hv.2⟩

/-- Needed to replace a long side by an unbounded one. -/
theorem ballCount_congr {N N' : Fin d → ℕ} {k : ℕ}
    (h : ∀ i, min (N i) (k + 1) = min (N' i) (k + 1)) :
    ballCount N k = ballCount N' k := by
  unfold ballCount
  congr 1
  ext v
  rw [Finset.mem_filter, Finset.mem_filter, mem_box, mem_box]
  refine and_congr_left fun hv => forall_congr' fun i => ?_
  have h1 : v i ≤ ∑ i, v i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have := h i
  omega

theorem lay_mono (N : Fin d → ℕ) (a : Fin d) : Monotone (lay N a) := ballCount_mono _

theorem ray_mono (N : Fin d → ℕ) (a : Fin d) : Monotone (ray N a) := fun _ _ hab =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem lay_mono_side {N N' : Fin d → ℕ} (h : ∀ i, N i ≤ N' i) (a : Fin d) (k : ℕ) :
    lay N a k ≤ lay N' a k :=
  ballCount_mono_side (fun i => by
    by_cases hi : i = a
    · simp [hi]
    · simp [Function.update_of_ne hi, h i]) k

theorem ray_mono_side {N N' : Fin d → ℕ} (h : ∀ i, N i ≤ N' i) (a : Fin d) (k : ℕ) :
    ray N a k ≤ ray N' a k := Finset.sum_le_sum fun u _ => lay_mono_side h a u

/-- Analytic facts on the limit functions `V = profileVolume α` and `A = layerDensity α`. The last
field is the strict monotonicity of `V / A`, written without division. -/
structure NiceDensity (α : Fin d → ℝ≥0∞) : Prop where
  deriv : ∀ r : ℝ, 0 ≤ r → HasDerivWithinAt (profileVolume α) (layerDensity α r) (Set.Ici 0) r
  cont : ContinuousOn (layerDensity α) (Set.Ici 0)
  strictMono : StrictMonoOn (layerDensity α) (Set.Ici 0)
  zero : layerDensity α 0 = 0
  unbounded : Tendsto (layerDensity α) atTop atTop
  vol_zero : profileVolume α 0 = 0
  vol_le : ∀ r : ℝ, 0 ≤ r → profileVolume α r ≤ r * layerDensity α r
  ratio : ∀ r r' : ℝ, 0 < r → r < r' →
    profileVolume α r * layerDensity α r' < profileVolume α r' * layerDensity α r

/-- Along the filter `L`, the counts `lay` and `ray` at radii asymptotic to `r` times the first
scale tend to `A r` and `V r` after division by `M` and by the first scale times `M`. -/
structure CountLimits (L : Filter ℕ) (N : ℕ → Fin d → ℕ) (M : ℕ → ℝ) (α : Fin d → ℝ≥0∞)
    (a : Fin d) : Prop where
  lay_tendsto : ∀ (h : ℕ → ℕ) (r : ℝ), 0 ≤ r →
    Tendsto (fun n => (h n : ℝ) / firstScale (N n) (M n)) L (𝓝 r) →
      Tendsto (fun n => (lay (N n) a (h n) : ℝ) / M n) L (𝓝 (layerDensity α r))
  ray_tendsto : ∀ (h : ℕ → ℕ) (r : ℝ), 0 ≤ r →
    Tendsto (fun n => (h n : ℝ) / firstScale (N n) (M n)) L (𝓝 r) →
      Tendsto (fun n => (ray (N n) a (h n) : ℝ) / (firstScale (N n) (M n) * M n)) L
        (𝓝 (profileVolume α r))

end SharpClassificationSavingProfilesUnrestricted
