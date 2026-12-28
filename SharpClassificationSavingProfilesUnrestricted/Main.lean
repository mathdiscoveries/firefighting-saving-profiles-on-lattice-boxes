/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Slab

/-!
# The whole result

The seven compared theorems are `first_scale_and_ratio_subsequence` (in `Scale`),
`layer_density_bijection` (in `Density`), `saving_profile_classification` (in `Profile`),
`constant_strength_escape_and_optimum` (in `Constant`), `exact_next_strengths` (in
`NextStrength`), `slab_crossover` (in `Slab`), and `saving_profiles_on_boxes` below, which
combines the other six.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

/-- **The whole result in one statement.** For a sequence of `d`-dimensional boxes with scaled
sides `a`, scaled ignition `z` and `d ≥ 2`, the three parts are as follows.

1. For every budget limit `(g, M, F)`: the first scale exists for all large `n`, the side ratios
   converge along a subsequence, and whenever they converge to `α`, the layer density is a
   bijection as in `layer_density_bijection` and, if a legal escaping sequence exists, the saving
   profiles are as in `saving_profile_classification`.
2. If `d ≥ 3`, every side tends to infinity and `n² = o(|Q_n|)`: for `1 ≤ k ≤ d + f - 2`, where at
   least `f` coordinates of the ignition recede from both endpoints, the conclusions of
   `constant_strength_escape_and_optimum` hold. If for every `n ≥ 1` each coordinate that does not
   recede from both endpoints is an endpoint, the exact values of `exact_next_strengths` hold.
3. For every slab `P_n × P_n × P_{w n}` with `w n → ∞` and `w n = o(n)` and every ignition with
   `s' n / n → z'`, the conclusions of `slab_crossover` hold. This part does not involve the
   boxes `N n`. -/
theorem saving_profiles_on_boxes {d : ℕ} (hd : 2 ≤ d) (N : ℕ → Fin d → ℕ)
    (s : ℕ → Vertex d) (a z : Fin d → ℝ) (hQ : ScaledBoxes N s a z) :
    (∀ (g : ℕ → ℕ → ℕ) (M : ℕ → ℝ) (F : ℝ → ℝ), BudgetLimit N g M F →
      (∀ᶠ n in atTop,
         IsLeast {t : ℝ | 1 ≤ t ∧ boxVolume (N n) t / t = M n} (firstScale (N n) (M n))) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α : Fin d → ℝ≥0∞, SideRatios (N ∘ φ) (M ∘ φ) α) ∧
      ∀ α : Fin d → ℝ≥0∞, SideRatios N M α →
        ((∃ i j, i ≠ j ∧ α i = ⊤ ∧ α j = ⊤) ∧
         (∀ r : ℝ, 0 ≤ r →
           HasDerivWithinAt (profileVolume α) (layerDensity α r) (Set.Ici 0) r) ∧
         ContinuousOn (layerDensity α) (Set.Ici 0) ∧
         StrictMonoOn (layerDensity α) (Set.Ici 0) ∧
         Set.BijOn (layerDensity α) (Set.Ici 0) (Set.Ici 0)) ∧
        ((∃ σ : ℕ → Strategy d, LegalSequence N s g σ ∧ Escaping N s M σ) →
          escapingLimits N s g M = deadlineProfiles a z α F ∧
          (∀ μ ∈ deadlineProfiles a z α F, ∃ σ : ℕ → Strategy d,
            LegalSequence N s g σ ∧ Escaping N s M σ ∧
              WeaklyConverges (fun n => savedMeasure (N n) (s n) (σ n) n (M n)) μ) ∧
          (∀ σ : ℕ → Strategy d, LegalSequence N s g σ → Escaping N s M σ → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ n in atTop, ((saved (N n) (s n) (σ n)).card : ℝ) / (firstScale (N n) (M n) * M n) ≤
              savedMass α 0 (F (radius a z)) + ε) ∧
          (∃ σ : ℕ → Strategy d, LegalSequence N s g σ ∧ Escaping N s M σ ∧
            Tendsto (fun n => ((saved (N n) (s n) (σ n)).card : ℝ) / (firstScale (N n) (M n) * M n))
              atTop (𝓝 (savedMass α 0 (F (radius a z))))) ∧
          (0 < F (radius a z) → ∀ μ ∈ escapingLimits N s g M,
            μ Set.univ = ENNReal.ofReal (savedMass α 0 (F (radius a z))) →
              ∃ x : Fin d → ℝ, IsCorner a x ∧ F (l1Dist x z) = F (radius a z) ∧
                μ = ENNReal.ofReal (savedMass α 0 (F (radius a z))) • Measure.dirac x))) ∧
    (3 ≤ d → (∀ i, Tendsto (fun n => N n i) atTop atTop) →
      ((fun n : ℕ => (n : ℝ) ^ 2) =o[atTop] fun n => ((box (N n)).card : ℝ)) →
      (∀ f : ℕ, f ≤ (freeCoordinates N s).card → ∀ k : ℕ, 1 ≤ k → k ≤ d + f - 2 →
        (∀ σ : ℕ → Strategy d, LegalSequence N s (fun _ _ => k) σ →
          Escaping N s (fun n => (n : ℝ)) σ) ∧
        BudgetLimit N (fun _ _ => k) (fun n => (n : ℝ)) (fun r => k * r) ∧
        (∀ α : Fin d → ℝ≥0∞, SideRatios N (fun n => (n : ℝ)) α →
          Tendsto (fun n => (maxSaved (N n) (s n) (fun _ => k) : ℝ) / (firstScale (N n) n * n))
            atTop (𝓝 (savedMass α 0 (k * radius a z))) ∧
          escapingLimits N s (fun _ _ => k) (fun n => (n : ℝ)) =
            deadlineProfiles a z α (fun r => k * r) ∧
          ∀ μ ∈ deadlineProfiles a z α (fun r => k * r), ∃ σ : ℕ → Strategy d,
            LegalSequence N s (fun _ _ => k) σ ∧ Escaping N s (fun n => (n : ℝ)) σ ∧
              WeaklyConverges (fun n => savedMeasure (N n) (s n) (σ n) n n) μ) ∧
        (∀ᶠ n : ℕ in atTop, ∃ h : ℕ, k * radius a z * n ≤ (layerCount (N n) h : ℝ)) ∧
        (fun n => (maxSaved (N n) (s n) (fun _ => k) : ℝ)) ~[atTop]
          (fun n => (ballCount (N n) (firstLayer (N n) (k * radius a z * n)) : ℝ)) ∧
        (∀ σ : ℕ → Strategy d, LegalSequence N s (fun _ _ => k) σ →
          Tendsto (fun n => ((saved (N n) (s n) (σ n)).card : ℝ) /
            (maxSaved (N n) (s n) (fun _ => k) : ℝ)) atTop (𝓝 1) →
          ∀ φ : ℕ → ℕ, StrictMono φ → ∀ μ : Measure (Fin d → ℝ),
            WeaklyConverges (fun j => savedMeasure (N (φ j)) (s (φ j)) (σ (φ j)) (φ j) (φ j)) μ →
              0 < μ Set.univ ∧ ∃ x : Fin d → ℝ, IsCorner a x ∧ l1Dist x z = radius a z ∧
                μ = μ Set.univ • Measure.dirac x)) ∧
      ((∀ i ∉ freeCoordinates N s, ∀ n, 1 ≤ n → s n i = 0 ∨ s n i = N n i - 1) →
        (1 ≤ (freeCoordinates N s).card → ∀ᶠ n in atTop,
          maxSaved (N n) (s n) (fun _ => d + (freeCoordinates N s).card - 1) + 2 =
            (box (N n)).card) ∧
        ((freeCoordinates N s).card = 0 → ∀ᶠ n in atTop,
          maxSaved (N n) (s n) (fun _ => d - 1) + 1 + (⨅ i, (N n i - 1)) = (box (N n)).card) ∧
        (∀ k : ℕ, d + (freeCoordinates N s).card ≤ k → ∀ᶠ n in atTop,
          maxSaved (N n) (s n) (fun _ => k) + 1 = (box (N n)).card))) ∧
    ∀ (w : ℕ → ℕ) (s' : ℕ → Vertex 3) (z' : Fin 3 → ℝ),
      (∀ n, 1 ≤ n → 0 < w n) → Tendsto w atTop atTop →
      ((fun n => (w n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) →
      (∀ n, 1 ≤ n → s' n ∈ box ![n, n, w n]) →
      (∀ i, Tendsto (fun n : ℕ => (s' n i : ℝ) / n) atTop (𝓝 (z' i))) →
        (fun n => (maxSaved ![n, n, w n] (s' n) (fun _ => 1) : ℝ)) ~[atTop]
          (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * slabLambda (radius ![1, 1, 0] z') (w n / √n)) ∧
        (Tendsto (fun n : ℕ => (w n : ℝ) / √n) atTop (𝓝 0) →
          (fun n => (maxSaved ![n, n, w n] (s' n) (fun _ => 1) : ℝ)) ~[atTop]
            (fun n : ℕ => radius ![1, 1, 0] z' ^ 2 * (n : ℝ) ^ 2 / (2 * w n))) ∧
        ((∀ᶠ n : ℕ in atTop, √(2 * radius ![1, 1, 0] z') ≤ (w n : ℝ) / √n) →
          (fun n => (maxSaved ![n, n, w n] (s' n) (fun _ => 1) : ℝ)) ~[atTop]
            (fun n : ℕ => √2 / 3 * radius ![1, 1, 0] z' ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))) ∧
        ¬ ∃ K p : ℝ, ∀ c : ℝ, 0 < c → c ≤ √(2 * radius ![1, 1, 0] z') →
          slabLambda (radius ![1, 1, 0] z') c = K * c ^ p := by
  refine ⟨fun g M F hB => ?_, fun hd3 hN hV => ⟨fun f hf k hk hkf => ?_, fun hends => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := first_scale_and_ratio_subsequence hd N s a z hQ g M F hB
    exact ⟨h1, h2, fun α hα => ⟨layer_density_bijection hd N s a z hQ g M F hB α hα,
      saving_profile_classification hd N s a z hQ g M F hB α hα⟩⟩
  · exact constant_strength_escape_and_optimum hd3 N s a z hQ hN hV f hf k hk hkf
  · exact exact_next_strengths hd N s hQ.ignition_mem hN hends
  · exact fun w s' z' h1 h2 h3 h4 h5 => slab_crossover w s' z' h1 h2 h3 h4 h5

end SharpClassificationSavingProfilesUnrestricted
