/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Constant
public import SharpClassificationSavingProfilesUnrestricted.SlabCounts

/-!
# The slab

Section 10 of the written proof, for one firefighter, `s_n / n → z`, `w → ∞` and `w = o(n)`. By the
constant-strength theorem the optimum is asymptotic to the size of a corner ball, and `SlabCounts`
evaluates this size asymptotically without separating the ranges of `w / √n`.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

/-- **The slab.** Let `Q_n = P_n × P_n × P_{w n}` with `w n → ∞` and `w n = o(n)`, let the ignition
satisfy `s n / n → z`, and let one firefighter act per turn. With `b = R` and `c_n = w n / √n`:

* `S_n` is asymptotically equivalent to `n^(3/2) Λ_b(c_n)`;
* if `c_n → 0`, then `S_n` is asymptotically equivalent to `b² n² / (2 w n)`;
* if `c_n ≥ √(2b)` for all large `n`, then `S_n` is asymptotically equivalent to
  `(√2 / 3) b^(3/2) n^(3/2)`;
* on `0 < c ≤ √(2b)` the function `Λ_b` is not a constant times a power of `c`. -/
theorem slab_crossover (w : ℕ → ℕ) (s : ℕ → Vertex 3) (z : Fin 3 → ℝ)
    (hpos : ∀ n, 1 ≤ n → 0 < w n) (hw : Tendsto w atTop atTop)
    (hthin : (fun n => (w n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ))
    (hs : ∀ n, 1 ≤ n → s n ∈ box ![n, n, w n])
    (hz : ∀ i, Tendsto (fun n : ℕ => (s n i : ℝ) / n) atTop (𝓝 (z i))) :
    (fun n => (maxSaved ![n, n, w n] (s n) (fun _ => 1) : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * slabLambda (radius ![1, 1, 0] z) (w n / √n)) ∧
    (Tendsto (fun n : ℕ => (w n : ℝ) / √n) atTop (𝓝 0) →
      (fun n => (maxSaved ![n, n, w n] (s n) (fun _ => 1) : ℝ)) ~[atTop]
        (fun n : ℕ => radius ![1, 1, 0] z ^ 2 * (n : ℝ) ^ 2 / (2 * w n))) ∧
    ((∀ᶠ n : ℕ in atTop, √(2 * radius ![1, 1, 0] z) ≤ (w n : ℝ) / √n) →
      (fun n => (maxSaved ![n, n, w n] (s n) (fun _ => 1) : ℝ)) ~[atTop]
        (fun n : ℕ => √2 / 3 * radius ![1, 1, 0] z ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))) ∧
    ¬ ∃ K p : ℝ, ∀ c : ℝ, 0 < c → c ≤ √(2 * radius ![1, 1, 0] z) →
      slabLambda (radius ![1, 1, 0] z) c = K * c ^ p := by
  have hb : 0 < radius ![1, 1, 0] z := radius_slab_pos z
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [div_self]; positivity
  have hQ : ScaledBoxes (fun n => ![n, n, w n]) s ![1, 1, 0] z := by
    refine ⟨fun n hn i => ?_, fun i => ?_, ⟨0, by simp⟩, hs, hz⟩
    · fin_cases i
      · exact hn
      · exact hn
      · exact hpos n hn
    · fin_cases i
      · exact hone
      · exact hone
      · exact hthin.tendsto_div_nhds_zero
  have hN : ∀ i, Tendsto (fun n : ℕ => (![n, n, w n] : Fin 3 → ℕ) i) atTop atTop := by
    intro i
    fin_cases i
    · exact tendsto_id
    · exact tendsto_id
    · exact hw
  have hV : (fun n : ℕ => (n : ℝ) ^ 2) =o[atTop]
      fun n => ((box ![n, n, w n]).card : ℝ) := by
    have h1 : ∀ n, ((box ![n, n, w n]).card : ℝ) = (n : ℝ) ^ 2 * w n := fun n => by
      rw [card_box, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    simp only [h1]
    have h2 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun n => (w n : ℝ) :=
      isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
        (tendsto_natCast_atTop_atTop.comp hw)))
    simpa using (isBigO_refl (fun n : ℕ => (n : ℝ) ^ 2) atTop).mul_isLittleO h2
  have h5 := (constant_strength_escape_and_optimum le_rfl _ s ![1, 1, 0] z hQ hN hV 0
    (Nat.zero_le _) 1 le_rfl (by norm_num)).2.2.2.2.1
  simp only [Nat.cast_one, one_mul] at h5
  have h1 := h5.trans (slab_ball_asymptotic hb hpos hw hthin)
  exact ⟨h1, fun h0 => h1.trans (slab_thin hb hpos h0), fun h0 => h1.trans (slab_thick hb h0),
    slabLambda_not_power hb⟩

end SharpClassificationSavingProfilesUnrestricted
