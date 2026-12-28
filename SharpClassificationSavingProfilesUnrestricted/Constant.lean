/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.NextStrength
public import SharpClassificationSavingProfilesUnrestricted.Profile

/-!
# The optimum at constant strength

The last part of Section 8 of the written proof. When every legal sequence escapes, the maximum
number of saved vertices follows the sharp bound along every filter on which the side ratios
converge. Ultrafilters replace the passage to subsequences with convergent ratios.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction NNReal

variable {d : ℕ}

/-- The compactness of `[0, ∞]`, in place of the choice of a subsequence. -/
theorem exists_ratios (U : Ultrafilter ℕ) (N : ℕ → Fin d → ℕ) (M : ℕ → ℝ) :
    ∃ α : Fin d → ℝ≥0∞, RatiosAlong (U : Filter ℕ) N M α := by
  let f : ℕ → Fin d → ℝ≥0∞ := fun n i => ENNReal.ofReal ((N n i : ℝ) / firstScale (N n) (M n))
  have h : Tendsto f U (𝓝 (U.map f).lim) := (U.map f).le_nhds_lim
  exact ⟨_, fun i => (tendsto_pi_nhds.1 h) i⟩

namespace Setting

variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞}

/-- The limit of `S_n / (T n)` in Section 8. -/
theorem max_tendsto [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hall : ∀ σ : ℕ → Strategy d, LegalSequence N s g σ → Escaping N s M σ)
    (h0 : 0 < F (radius a z)) :
    Tendsto (fun n => (maxSaved (N n) (s n) (g n) : ℝ) / (firstScale (N n) (M n) * M n)) L
      (𝓝 (savedMass α 0 (F (radius a z)))) := by
  have hD := E.nice
  have ha : ∀ i, 0 ≤ a i := E.boxes.limit_nonneg
  obtain ⟨i0, hi0⟩ := E.boxes.macroscopic
  have hC := countLimits_of_ratios E.ratios E.le E.boxes E.budget.scale_tendsto
    E.budget.scale_small hi0
  rw [Metric.tendsto_nhds]
  intro ε hε
  choose σ hσ hσm using fun n => exists_maxSaved (N n) (s n) (g n)
  have hup := E.upper_bound hd (fun n _ => hσ n) (hall σ fun n _ => hσ n) (half_pos hε)
  -- a slightly smaller price at the farthest corner
  obtain ⟨b, hb0, hb1, hb2⟩ : ∃ b, 0 < b ∧ b < F (radius a z) ∧
      savedMass α 0 (F (radius a z)) - ε / 2 < savedMass α 0 b := by
    have hc := (hD.savedMass_continuousOn 0 _ (Set.mem_Ici.2 h0.le)).eventually_const_lt
      (sub_lt_self (savedMass α 0 (F (radius a z))) (half_pos hε))
    rw [nhdsWithin_eq_nhds.2 (Ici_mem_nhds h0)] at hc
    obtain ⟨b, h1, h2⟩ := (hc.filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsLT h0)).exists
    exact ⟨b, h2.1, h2.2, h1⟩
  have hx0R : l1Dist (farCorner a z) z = radius a z := (radius_eq ha z).symm
  obtain ⟨τ, hτ, _, p, r, _, _, hball, hcount⟩ := realize_finite E.le E.boxes E.budget E.ratios hD
    hi0 hC (σ₀ := fun _ _ => ∅) (fun n _ => idle_legal _ _ _) (u := fun _ => 0)
    (by simp)
    (m := 1) (fun _ => farCorner a z) (fun _ => farCorner_mem ha z) (fun _ => b) (fun _ => hb0)
    (fun _ => by simpa [hx0R] using hb1)
  filter_upwards [hup, hball, hcount 0 (ε / 2) (half_pos hε), E.scale, E.M_pos, E.ge 1]
    with n h1 h2 h3 h4 h5 h6
  have hP : 0 < firstScale (N n) (M n) * M n := mul_pos (by linarith [h4.1]) h5
  rw [hσm n] at h1
  have h7 : ((((box (N n)).filter fun v => nd (p n 0) v ≤ r n 0).card : ℕ) : ℝ) ≤
      maxSaved (N n) (s n) (g n) := by
    exact_mod_cast (Finset.card_le_card (h2.1 0)).trans
      (saved_card_le_maxSaved (hτ n (by exact_mod_cast h6)))
  have h8 := h3.2.trans h7
  rw [interiorCount_corner (farCorner_isCorner a z), ← le_div_iff₀ hP] at h8
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The crossing argument for `h_n` in Section 8. -/
theorem first_layer [L.NeBot] (E : Setting L N s a z g M F α) {B : ℝ} (hB : 0 < B) :
    (∀ᶠ n in L, ∃ h : ℕ, B * M n ≤ (layerCount (N n) h : ℝ)) ∧
    Tendsto (fun n => (ballCount (N n) (firstLayer (N n) (B * M n)) : ℝ) /
      (firstScale (N n) (M n) * M n)) L (𝓝 (savedMass α 0 B)) := by
  have hD := E.nice
  obtain ⟨i0, hi0⟩ := E.boxes.macroscopic
  have hC := countLimits_of_ratios E.ratios E.le E.boxes E.budget.scale_tendsto
    E.budget.scale_small hi0
  obtain ⟨r, hr0, hrB, hrV⟩ := hD.exists_radius hB.le 0
  rw [pow_zero, one_mul] at hrB hrV
  have hr : 0 < r := by
    refine hr0.lt_of_ne fun h => ?_
    rw [← h, hD.zero] at hrB; linarith
  have hfl : ∀ q : ℝ, 0 ≤ q → Tendsto (fun n => ((⌊q * firstScale (N n) (M n)⌋₊ : ℕ) : ℝ) /
      firstScale (N n) (M n)) L (𝓝 q) := fun q hq => tendsto_floor_mul_div E.scale_top hq
  -- radii on both sides of `r`
  have hside : ∀ q : ℝ, 0 < q → ∀ᶠ n in L, ⌊q * firstScale (N n) (M n)⌋₊ < N n i0 := by
    intro q hq
    filter_upwards [E.scale_le (show 0 < a i0 / 2 / q by positivity),
      E.side_ge (show a i0 / 2 < a i0 by linarith), E.scale] with n h1 h2 h3
    have h4 : ((⌊q * firstScale (N n) (M n)⌋₊ : ℕ) : ℝ) < N n i0 := by
      refine lt_of_le_of_lt (Nat.floor_le (by nlinarith [h3.1])) ?_
      calc q * firstScale (N n) (M n) ≤ q * (a i0 / 2 / q * n) := by gcongr
        _ = a i0 / 2 * n := by field_simp
        _ < _ := by linarith
    exact_mod_cast h4
  have hhi : ∀ q : ℝ, r < q → ∀ᶠ n in L,
      B * M n ≤ (layerCount (N n) ⌊q * firstScale (N n) (M n)⌋₊ : ℝ) := by
    intro q hq
    have h1 : B < layerDensity α q := by
      rw [← hrB]; exact hD.strictMono hr0 (Set.mem_Ici.2 (hr0.trans hq.le)) hq
    filter_upwards [(hC.lay_tendsto _ q (hr0.trans hq.le)
      (hfl q (hr0.trans hq.le))).eventually_const_lt h1, hside q (hr.trans hq), E.M_pos]
      with n h2 h3 h4
    rw [layerCount_eq_lay h3]
    exact ((lt_div_iff₀ h4).1 h2).le
  have hlo : ∀ q : ℝ, 0 < q → q < r → ∀ᶠ n in L, ∀ h ≤ ⌊q * firstScale (N n) (M n)⌋₊,
      (layerCount (N n) h : ℝ) < B * M n := by
    intro q hq0 hq
    have h1 : layerDensity α q < B := by
      rw [← hrB]; exact hD.strictMono (Set.mem_Ici.2 hq0.le) hr0 hq
    filter_upwards [(hC.lay_tendsto _ q hq0.le (hfl q hq0.le)).eventually_lt_const h1,
      hside q hq0, E.M_pos] with n h2 h3 h4 h hh
    rw [layerCount_eq_lay (hh.trans_lt h3)]
    refine lt_of_le_of_lt (Nat.cast_le.2 (lay_mono _ _ hh)) ?_
    exact (div_lt_iff₀ h4).1 h2
  have hex : ∀ᶠ n in L, ∃ h : ℕ, B * M n ≤ (layerCount (N n) h : ℝ) :=
    (hhi (r + 1) (by linarith)).mono fun n h => ⟨_, h⟩
  refine ⟨hex, ?_⟩
  have hlim : Tendsto (fun n => (firstLayer (N n) (B * M n) : ℝ) / firstScale (N n) (M n)) L
      (𝓝 r) := by
    refine tendsto_order.2 ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨q', h1, h2⟩ := exists_between (max_lt hq hr)
      have hq'0 : 0 < q' := (le_max_right _ _).trans_lt h1
      filter_upwards [hlo q' hq'0 h2, hex, (hfl q' hq'0.le).eventually_const_lt
        ((le_max_left _ _).trans_lt h1), E.scale] with n h3 h4 h5 h6
      have hT : 0 < firstScale (N n) (M n) := by linarith [h6.1]
      refine h5.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hT.le)
      by_contra hcon
      push Not at hcon
      have h7 : B * M n ≤ (layerCount (N n) (firstLayer (N n) (B * M n)) : ℝ) := Nat.sInf_mem h4
      exact absurd h7 (not_le.2 (h3 _ hcon.le))
    · obtain ⟨q', h1, h2⟩ := exists_between hq
      filter_upwards [hhi q' h1, (hfl q' (hr0.trans h1.le)).eventually_lt_const h2, E.scale]
        with n h3 h5 h6
      have hT : 0 < firstScale (N n) (M n) := by linarith [h6.1]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.sInf_le h3)) hT.le) h5
  rw [hrV]
  refine (hC.ray_tendsto _ r hr0 hlim).congr' ?_
  filter_upwards [hlim.eventually_lt_const (show r < r + 1 by linarith),
    hside (r + 1) (by linarith),
    E.scale] with n h1 h2 h3
  have hT : 0 < firstScale (N n) (M n) := by linarith [h3.1]
  rw [ballCount_eq_ray (a := i0)]
  exact lt_of_le_of_lt (Nat.le_floor ((div_lt_iff₀ hT).1 h1).le) h2

end Setting

/-- **Constant strength.** Let `d ≥ 3`, let the boxes and ignitions satisfy `ScaledBoxes N s a z`,
let every side tend to infinity with `n² = o(|Q_n|)`, and let at least `f` coordinates of the
ignition recede from both endpoints. For a constant number `k` of firefighters with
`1 ≤ k ≤ d + f - 2` and the budget scale `M n = n`:

* every legal sequence is escaping;
* the allowances satisfy the budget hypothesis with `F(r) = k r`. Under `ScaledBoxes N s a z`,
  whenever the side ratios converge, `saving_profile_classification` applies, and every legal
  sequence meets its escape condition;
* if the ratios `N n i / T_n` tend to `α i`, then `S_n / (T_n n)` tends to `H_0(kR)`, and the
  limits of the saved measures are exactly the measures of `deadlineProfiles` for `F(r) = k r`, each
  of them realized along the full sequence by a legal escaping sequence;
* without that convergence, for all large `n` some layer has at least `k R n` vertices, and `S_n` is
  asymptotically equivalent to the number of vertices with coordinate sum at most `h_n`, where `h_n`
  is the smallest sum whose layer has at least `k R n` vertices;
* if a legal sequence saves `(1 + o(1)) S_n` vertices, then every weak limit of its saved measures
  along a subsequence is a positive point mass at one corner at distance `R` from `z`. -/
theorem constant_strength_escape_and_optimum {d : ℕ} (hd : 3 ≤ d) (N : ℕ → Fin d → ℕ)
    (s : ℕ → Vertex d) (a z : Fin d → ℝ) (hQ : ScaledBoxes N s a z)
    (hN : ∀ i, Tendsto (fun n => N n i) atTop atTop)
    (hV : (fun n : ℕ => (n : ℝ) ^ 2) =o[atTop] fun n => ((box (N n)).card : ℝ))
    (f : ℕ) (hf : f ≤ (freeCoordinates N s).card)
    (k : ℕ) (hk : 1 ≤ k) (hkf : k ≤ d + f - 2) :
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
            μ = μ Set.univ • Measure.dirac x) := by
  have hd2 : 2 ≤ d := by omega
  have hall := constant_escaping hd N s a z hQ hN hV f hf k hk hkf
  have hB := constant_budget (N := N) hV k
  have ha : ∀ i, 0 ≤ a i := hQ.limit_nonneg
  obtain ⟨i0, hi0⟩ := hQ.macroscopic
  have hR := radius_pos ha z hi0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkR : 0 < k * radius a z := mul_pos hk0 hR
  -- the setting along any ultrafilter
  have hset : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ α : Fin d → ℝ≥0∞,
      Setting (U : Filter ℕ) N s a z (fun _ _ => k) (fun n => (n : ℝ)) (fun r => k * r) α := by
    intro U hU
    obtain ⟨α, hα⟩ := exists_ratios U N (fun n => (n : ℝ))
    exact ⟨α, hU, hQ, hB, hα⟩
  refine ⟨hall, hB, fun α hα => ?_, ?_, ?_, ?_⟩
  · have E : Setting atTop N s a z (fun _ _ => k) (fun n => (n : ℝ)) (fun r => k * r) α :=
      ⟨le_rfl, hQ, hB, hα⟩
    have hcl := saving_profile_classification hd2 N s a z hQ (fun _ _ => k) (fun n => (n : ℝ))
      (fun r => k * r) hB α hα ⟨fun _ _ => ∅, fun n _ => idle_legal _ _ _,
        hall _ fun n _ => idle_legal _ _ _⟩
    exact ⟨E.max_tendsto hd2 hall hkR, hcl.1, hcl.2.1⟩
  · refine mem_iff_ultrafilter.2 fun U hU => ?_
    obtain ⟨α, E⟩ := hset U hU
    exact (E.first_layer hkR).1
  · have hpos : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∃ c : ℝ, 0 < c ∧
        Tendsto (fun n : ℕ => (maxSaved (N n) (s n) (fun _ => k) : ℝ) /
          (firstScale (N n) (n : ℝ) * n)) U (𝓝 c) ∧
        Tendsto (fun n : ℕ => (ballCount (N n) (firstLayer (N n) (k * radius a z * n)) : ℝ) /
          (firstScale (N n) (n : ℝ) * n)) U (𝓝 c) := by
      intro U hU
      obtain ⟨α, E⟩ := hset U hU
      exact ⟨_, E.nice.savedMass_pos 0 hkR, E.max_tendsto hd2 hall hkR, (E.first_layer hkR).2⟩
    have hne : ∀ᶠ n : ℕ in atTop,
        (ballCount (N n) (firstLayer (N n) (k * radius a z * n)) : ℝ) ≠ 0 := by
      refine mem_iff_ultrafilter.2 fun U hU => ?_
      obtain ⟨c, hc, _, h2⟩ := hpos U hU
      filter_upwards [h2.eventually_const_lt hc] with n hn h0
      rw [h0, zero_div] at hn
      exact lt_irrefl _ hn
    rw [isEquivalent_iff_tendsto_one hne, tendsto_iff_ultrafilter]
    intro U hU
    obtain ⟨c, hc, h1, h2⟩ := hpos U hU
    have h3 := h1.div h2 hc.ne'
    rw [div_self hc.ne'] at h3
    refine h3.congr' ?_
    filter_upwards [h2.eventually_const_lt hc] with n hn
    have hP : firstScale (N n) (n : ℝ) * n ≠ 0 := by
      intro h0; rw [h0, div_zero] at hn; exact lt_irrefl _ hn
    simp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hP _ _
  · intro σ hσ hopt φ hφ μ hμ
    have hL : map φ atTop ≤ atTop := hφ.tendsto_atTop
    set U := Ultrafilter.of (map φ atTop) with hU
    have hUφ : (U : Filter ℕ) ≤ map φ atTop := Ultrafilter.of_le _
    obtain ⟨α, E⟩ := hset U (hUφ.trans hL)
    have hlim : LimitAlong (U : Filter ℕ) N s (fun n => (n : ℝ)) σ μ :=
      ⟨hμ.1, fun h => (tendsto_map'_iff.2 (hμ.2 h)).mono_left hUφ⟩
    have := hμ.1
    have hD := E.nice
    have hH := hD.savedMass_pos 0 hkR
    -- the limit has the largest possible mass
    have h1 : Tendsto (fun n : ℕ => ((saved (N n) (s n) (σ n)).card : ℝ) /
        (firstScale (N n) (n : ℝ) * n)) U (𝓝 (1 * savedMass α 0 (k * radius a z))) := by
      have hm := E.max_tendsto hd2 hall hkR
      refine ((hopt.mono_left (hUφ.trans hL)).mul hm).congr' ?_
      filter_upwards [hm.eventually_const_lt hH] with n hn
      have h0 : (maxSaved (N n) (s n) (fun _ => k) : ℝ) ≠ 0 := by
        intro h0; rw [h0, zero_div] at hn; exact lt_irrefl _ hn
      field_simp
    rw [one_mul] at h1
    have h2 := tendsto_nhds_unique (E.mass_tendsto hlim) h1
    have h3 : μ Set.univ = ENNReal.ofReal (savedMass α 0 (k * radius a z)) := by
      rw [← h2, ofReal_measureReal]
    obtain ⟨x, hx1, hx2, hx3⟩ := profile_extremal hD hR.le hkR hB.limit_monotone
      (E.limit_mem_profiles hd2 hσ (hall σ hσ) hlim) h3
    refine ⟨by rw [h3]; exact ENNReal.ofReal_pos.2 hH, x, hx1, mul_left_cancel₀ hk0.ne' hx2, ?_⟩
    rw [h3]; exact hx3

end SharpClassificationSavingProfilesUnrestricted
