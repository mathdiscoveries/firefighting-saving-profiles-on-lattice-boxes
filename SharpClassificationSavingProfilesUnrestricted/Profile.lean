/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Sufficiency

/-!
# The classification of saving profiles

The diagonal choice of Section 7 of the written proof and the compared theorem
`saving_profile_classification`.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction NNReal

variable {d : ℕ}

/-- Used to cut a profile down to finitely many atoms. -/
theorem finset_cost_le {z : Fin d → ℝ} {F : ℝ → ℝ} {X : Set (Fin d → ℝ)} {b : (Fin d → ℝ) → ℝ}
    (hb : ∀ x ∈ X, 0 < b x)
    (hF : ∀ r : ℝ, 0 ≤ r →
      ∑' x : {x // x ∈ X ∧ l1Dist x z ≤ r}, ENNReal.ofReal (b x) ≤ ENNReal.ofReal (F r))
    {r : ℝ} (hr : 0 ≤ r) (hFr : 0 ≤ F r) (Y : Finset (Fin d → ℝ))
    (hY : ∀ y ∈ Y, y ∈ X ∧ l1Dist y z ≤ r) : ∑ y ∈ Y, b y ≤ F r := by
  rw [← ENNReal.ofReal_le_ofReal_iff hFr,
    ENNReal.ofReal_sum_of_nonneg fun y hy => (hb y (hY y hy).1).le]
  refine le_trans ?_ (hF r hr)
  let e : Y ↪ {x // x ∈ X ∧ l1Dist x z ≤ r} :=
    ⟨fun y => ⟨y, hY y y.2⟩, fun x y h => Subtype.ext (Subtype.mk.inj h)⟩
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (Finset.univ.map e))
  rw [Finset.sum_map, ← Finset.sum_coe_sort Y]
  rfl

namespace Setting

variable {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞}

/-- **Sufficiency.** The diagonal choice at the end of Section 7. -/
theorem realize_profile (E : Setting atTop N s a z g M F α) (hd : 2 ≤ d) {σ₀ : ℕ → Strategy d}
    (hσ₀ : LegalSequence N s g σ₀) {u : ℕ → ℕ}
    (hu : (fun n => (u n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ))
    (hub : Tendsto (fun n => ((burning (N n) (s n) (σ₀ n) (u n)).card : ℝ) /
      (firstScale (N n) (M n) * M n)) atTop atTop)
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ deadlineProfiles a z α F) :
    ∃ σ : ℕ → Strategy d, Extends N s g u σ₀ σ ∧ LimitAlong atTop N s M σ μ := by
  have hD := E.nice
  have ha : ∀ i, 0 ≤ a i := E.boxes.limit_nonneg
  obtain ⟨i0, hi0⟩ := E.boxes.macroscopic
  have hR := radius_pos ha z hi0
  have hmu := profile_mass_le hD hR.le (E.F_nonneg hR.le) hμ
  obtain ⟨X, b, hXc, hXa, hb, hF, hμe⟩ := hμ
  have hmuniv := profile_univ μ hμe
  have hfin : IsFiniteMeasure μ := ⟨hmu.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 hXc
  -- the first points of the list
  have hSfin : ∀ j : ℕ, {x | x ∈ X ∧ f x ≤ j}.Finite := fun j =>
    Set.Finite.of_finite_image ((Set.finite_Iic j).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
      (hf.mono fun x hx => hx.1)
  let Y : ℕ → Finset (Fin d → ℝ) := fun j => (hSfin j).toFinset
  have hY : ∀ j x, x ∈ Y j ↔ x ∈ X ∧ f x ≤ j := fun j x => by simp [Y]
  let θ : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 2)
  have hθ : ∀ j, 0 < θ j ∧ θ j < 1 := fun j => by
    have h1 : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    have h2 : 1 / ((j : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; have := j.cast_nonneg (α := ℝ); linarith
    exact ⟨by simp only [θ]; linarith, by simp only [θ]; linarith⟩
  have hθ1 : Tendsto θ atTop (𝓝 1) := by
    have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rwa [sub_zero] at h2
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε : ∀ j, 0 < ε j := fun j => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hfam : ∀ j, ∃ σ : ℕ → Strategy d, Extends N s g u σ₀ σ ∧ ∀ᶠ n : ℕ in atTop,
      ((saved (N n) (s n) (σ n)).card : ℝ) ≤
        (∑ x ∈ Y j, savedMass α (interiorCount a x) (θ j * b x) + ε j) *
          (firstScale (N n) (M n) * M n) ∧
      ∀ x ∈ Y j, (savedMass α (interiorCount a x) (θ j * b x) - ε j) *
        (firstScale (N n) (M n) * M n) ≤
          ((saved (N n) (s n) (σ n) ∩ window (N n) a x n (ε j * n)).card : ℝ) := by
    intro j
    refine E.finite_good hd hσ₀ hu hub (Y j) (fun x hx => hXa ((hY j x).1 hx).1)
      (fun x => θ j * b x) (fun x hx => mul_pos (hθ j).1 (hb x ((hY j x).1 hx).1)) ?_ (hε j)
    intro x hx
    have hr := l1Dist_nonneg x z
    have h1 := finset_cost_le hb hF hr (E.F_nonneg hr)
      ((Y j).filter fun y => l1Dist y z ≤ l1Dist x z) fun y hy =>
        ⟨((hY j y).1 (Finset.mem_filter.1 hy).1).1, (Finset.mem_filter.1 hy).2⟩
    have h2 : 0 < ∑ y ∈ (Y j).filter (fun y => l1Dist y z ≤ l1Dist x z), b y :=
      Finset.sum_pos (fun y hy => hb y ((hY j y).1 (Finset.mem_filter.1 hy).1).1)
        ⟨x, Finset.mem_filter.2 ⟨hx, le_rfl⟩⟩
    rw [← Finset.mul_sum]
    exact (mul_lt_of_lt_one_left h2 (hθ j).2).trans_le h1
  choose τ hτ hgood using hfam
  choose n0 hn0 using fun j => eventually_atTop.1 (hgood j)
  -- the diagonal choice
  let J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => n0 j ≤ n) n
  have hJ : ∀ n, n0 0 ≤ n → n0 (J n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun j => n0 j ≤ n) (Nat.zero_le n) hn
  have hJtop : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop (max j (n0 j))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  let σ : ℕ → Strategy d := fun n => τ (J n) n
  have hext : Extends N s g u σ₀ σ :=
    ⟨fun n hn => (hτ (J n)).1 n hn, fun n hn => (hτ (J n)).2 n hn⟩
  have hesc : Escaping N s M σ := hext.escaping hu hub
  have hgoodσ := (eventually_ge_atTop (n0 0)).mono fun n hn => hn0 (J n) n (hJ n hn)
  refine ⟨σ, hext, hfin, fun h => ?_⟩
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have E' := E.mono hU
  obtain ⟨ν, hν⟩ := E'.exists_limit hd hext.1 hesc
  have := hν.1
  -- the limit has at least the prescribed atoms
  have hatom : ∀ x ∈ X, savedMass α (interiorCount a x) (b x) ≤ ν.real {x} := by
    intro x hx
    have hlim : Tendsto (fun n => savedMass α (interiorCount a x) (θ (J n) * b x) - ε (J n)) atTop
        (𝓝 (savedMass α (interiorCount a x) (b x))) := by
      have h1 : Tendsto (fun n => θ (J n) * b x) atTop (𝓝[Set.Ici 0] (b x)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
          mul_nonneg (hθ _).1.le (hb x hx).le⟩
        have h2 := (hθ1.comp hJtop).mul_const (b x)
        rwa [one_mul] at h2
      have h2 := ((hD.savedMass_continuousOn (interiorCount a x) (b x) (hb x hx).le).tendsto.comp
        h1).sub (hε0.comp hJtop)
      rwa [sub_zero] at h2
    have hball : ∀ η : ℝ, 0 < η → savedMass α (interiorCount a x) (b x) ≤
        ν.real (Metric.closedBall x η) := by
      intro η hη
      have h1 : ∫ y, bump x η y ∂ν ≤ ν.real (Metric.closedBall x η) := by
        rw [← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
        refine integral_mono ((bump x η).integrable _) ?_ fun y => ?_
        · exact (integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet
        · by_cases hy : y ∈ Metric.closedBall x η
          · rw [Set.indicator_of_mem hy]; exact bump_le_one _ _ _
          · rw [Set.indicator_of_notMem hy]
            exact (bump_eq_zero hη (not_le.1 fun h => hy (Metric.mem_closedBall.2 h)).le).le
      refine le_trans (le_of_tendsto_of_tendsto (hlim.mono_left hU) (hν.2 (bump x η)) ?_) h1
      have h2 : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ i, ¬ 0 < a i → (N n i : ℝ) / n < η / 2 := by
        rw [eventually_all]
        intro i
        by_cases hi : 0 < a i
        · simp [hi]
        · have h3 := (E.boxes.side_tendsto i).mono_left hU
          rw [le_antisymm (not_lt.1 hi) (ha i)] at h3
          exact (h3.eventually_lt_const (half_pos hη)).mono fun n h _ => h
      filter_upwards [hU hgoodσ, h2, E'.scale, E'.M_pos, E'.ge 1,
        hU ((hε0.comp hJtop).eventually_lt_const (half_pos hη)),
        hU (hJtop.eventually_ge_atTop (f x))] with n h3 h4 h5 h6 h7 h8 h9
      have hn : (0 : ℝ) < n := by linarith
      have hP : 0 < firstScale (N n) (M n) * M n := mul_pos (by linarith [h5.1]) h6
      rw [integral_savedMeasure hP.le, le_div_iff₀ hP]
      refine (h3.2 x ((hY _ x).2 ⟨hx, h9⟩)).trans ?_
      change ((saved (N n) (s n) (σ n) ∩ window (N n) a x n (ε (J n) * n)).card : ℝ) ≤ _
      rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
      push_cast
      refine Finset.sum_le_sum fun v hv => ?_
      split_ifs with hw
      · refine (bump_eq_one hη ((dist_pi_le_iff (by positivity)).2 fun i => ?_)).ge
        rw [Real.dist_eq]
        by_cases hi : 0 < a i
        · have h10 := (Finset.mem_filter.1 hw).2 i hi
          have h11 : (v i : ℝ) / n - x i = ((v i : ℝ) - x i * n) / n := by field_simp
          rw [h11, abs_div, abs_of_pos hn, div_le_iff₀ hn]
          exact h10.trans (mul_le_mul_of_nonneg_right (le_of_lt h8) hn.le)
        · have h0 : a i = 0 := le_antisymm (not_lt.1 hi) (ha i)
          have hx0 : x i = 0 := le_antisymm (h0 ▸ (hXa hx).2 i) ((hXa hx).1 i)
          rw [hx0, sub_zero, abs_of_nonneg (by positivity)]
          refine le_trans ?_ (h4 i hi).le
          exact div_le_div_of_nonneg_right
            (Nat.cast_le.2 (mem_box.1 (mem_saved.1 hv).1 i).le) hn.le
      · exact bump_nonneg _ _ _
    have h1 := (ENNReal.tendsto_toReal (measure_ne_top ν {x})).comp (tendsto_ball_atom ν x)
    exact ge_of_tendsto' h1 fun m => hball _ (by positivity)
  -- and at most the prescribed total mass
  have hmass : ν Set.univ ≤ μ Set.univ := by
    have h1 : ∀ᶠ n in (U : Filter ℕ), ((saved (N n) (s n) (σ n)).card : ℝ) /
        (firstScale (N n) (M n) * M n) ≤ μ.real Set.univ + ε (J n) := by
      filter_upwards [hU hgoodσ, E'.scale, E'.M_pos] with n h3 h5 h6
      have hP : 0 < firstScale (N n) (M n) * M n := mul_pos (by linarith [h5.1]) h6
      rw [div_le_iff₀ hP]
      refine h3.1.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) hP.le)
      have h7 : ∑ x ∈ Y (J n), savedMass α (interiorCount a x) (b x) ≤ μ.real Set.univ := by
        rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), hmuniv,
          ENNReal.ofReal_sum_of_nonneg fun x hx =>
            hD.savedMass_nonneg _ (hb x ((hY _ x).1 hx).1).le]
        let e : Y (J n) ↪ X := ⟨fun y => ⟨y, ((hY _ _).1 y.2).1⟩,
          fun x y h => Subtype.ext (Subtype.mk.inj h)⟩
        refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (Finset.univ.map e))
        rw [Finset.sum_map, ← Finset.sum_coe_sort (Y (J n))]
        rfl
      refine le_trans (Finset.sum_le_sum fun x hx => ?_) h7
      have hbx := hb x ((hY _ x).1 hx).1
      exact (hD.savedMass_strictMonoOn _).monotoneOn (Set.mem_Ici.2 (mul_pos (hθ _).1 hbx).le)
        (Set.mem_Ici.2 hbx.le) (mul_le_of_le_one_left hbx.le (hθ _).2.le)
    have h2 : Tendsto (fun n => μ.real Set.univ + ε (J n)) (U : Filter ℕ)
        (𝓝 (μ.real Set.univ + 0)) := tendsto_const_nhds.add ((hε0.comp hJtop).mono_left hU)
    rw [add_zero] at h2
    have h3 := le_of_tendsto_of_tendsto (E'.mass_tendsto hν) h2 h1
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h3
  have hle : μ ≤ ν := by
    refine le_trans ?_ (Measure.restrict_le_self (s := X))
    have h0 : (ν.restrict X) Xᶜ = 0 := by
      rw [Measure.restrict_apply hXc.measurableSet.compl, Set.compl_inter_self, measure_empty]
    rw [eq_sum_dirac hXc h0, hμe]
    refine Measure.le_iff.2 fun t ht => ?_
    rw [Measure.sum_apply _ ht, Measure.sum_apply _ ht]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    gcongr
    rw [Measure.restrict_apply (measurableSet_singleton _),
      Set.inter_eq_left.2 (Set.singleton_subset_iff.2 x.2)]
    exact ENNReal.ofReal_le_of_le_toReal (hatom x x.2)
  have heq : μ = ν := Measure.eq_of_le_of_measure_univ_eq hle (le_antisymm (hle _) hmass)
  rw [heq]
  exact hν.2 h

/-- The profile that attains the bound, from the end of Section 7. -/
theorem _root_.SharpClassificationSavingProfilesUnrestricted.exists_max_profile
    {a z : Fin d → ℝ} {α : Fin d → ℝ≥0∞} {F : ℝ → ℝ} (hD : NiceDensity α)
    (ha : ∀ i, 0 ≤ a i) (hR : 0 ≤ radius a z) (hF0 : 0 ≤ F (radius a z))
    (hFm : MonotoneOn F (Set.Ici 0)) : ∃ μ ∈ deadlineProfiles a z α F,
      μ Set.univ = ENNReal.ofReal (savedMass α 0 (F (radius a z))) := by
  set x0 := farCorner a z with hx0
  have hx0R : l1Dist x0 z = radius a z := (radius_eq ha z).symm
  rcases hF0.lt_or_eq with h0 | h0
  · refine ⟨_, ⟨{x0}, fun _ => F (radius a z), Set.countable_singleton _,
      Set.singleton_subset_iff.2 (farCorner_mem ha z), fun _ _ => h0, fun r hr => ?_, rfl⟩, ?_⟩
    · by_cases h : l1Dist x0 z ≤ r
      · rw [tsum_eq_single ⟨x0, rfl, h⟩ fun y hy => absurd (Subtype.ext y.2.1) hy]
        exact ENNReal.ofReal_le_ofReal (hFm hR hr (hx0R ▸ h))
      · have : IsEmpty {x // x ∈ ({x0} : Set (Fin d → ℝ)) ∧ l1Dist x z ≤ r} :=
          ⟨fun y => h (by have h1 := y.2.2; rwa [Set.mem_singleton_iff.1 y.2.1] at h1)⟩
        simp
    · rw [profile_univ (X := {x0}) (b := fun _ => F (radius a z)) (α := α) (a := a) _ rfl,
        tsum_eq_single (⟨x0, Set.mem_singleton _⟩ : ({x0} : Set (Fin d → ℝ)))
          fun y hy => absurd (Subtype.ext (Set.mem_singleton_iff.1 y.2)) hy,
        interiorCount_corner (farCorner_isCorner a z)]
  · refine ⟨_, ⟨∅, fun _ => 0, Set.countable_empty, Set.empty_subset _, by simp, fun r hr => ?_,
      rfl⟩, ?_⟩
    · have : IsEmpty {x // x ∈ (∅ : Set (Fin d → ℝ)) ∧ l1Dist x z ≤ r} := ⟨fun y => y.2.1⟩
      simp
    · rw [← h0, hD.savedMass_zero]
      simp

/-- The upper bound on the normalized counts in Section 6, along a filter. -/
theorem upper_bound {L : Filter ℕ} (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    {σ : ℕ → Strategy d} (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in L, ((saved (N n) (s n) (σ n)).card : ℝ) /
      (firstScale (N n) (M n) * M n) ≤ savedMass α 0 (F (radius a z)) + ε := by
  refine mem_iff_ultrafilter.2 fun U hU => ?_
  change ∀ᶠ n in (U : Filter ℕ), _
  have E' := E.mono hU
  have ha : ∀ i, 0 ≤ a i := E.boxes.limit_nonneg
  obtain ⟨i0, hi0⟩ := E.boxes.macroscopic
  have hR := radius_pos ha z hi0
  obtain ⟨ν, hν⟩ := E'.exists_limit hd hσ hesc
  have := hν.1
  have h1 := profile_mass_le E'.nice hR.le (E.F_nonneg hR.le) (E'.limit_mem_profiles hd hσ hesc hν)
  have h2 : ν.real Set.univ ≤ savedMass α 0 (F (radius a z)) :=
    ENNReal.toReal_le_of_le_ofReal (E'.nice.savedMass_nonneg 0 (E.F_nonneg hR.le)) h1
  exact ((E'.mass_tendsto hν).eventually_lt_const (by linarith)).mono fun n h => h.le

end Setting

/-- **The saving profiles.** Suppose that at least one legal escaping sequence exists. Then

* the weak subsequential limits of the normalized saved measures over all legal escaping sequences
  are exactly the measures of `deadlineProfiles`, among them the zero measure;
* each of these measures is the weak limit, along the full sequence, of one legal escaping sequence;
* for every legal escaping sequence and every `ε > 0`, the normalized number of saved vertices is at
  most `H_0(F(R)) + ε` for all large `n`;
* some legal escaping sequence has normalized numbers of saved vertices that tend to `H_0(F(R))`;
* if `F(R) > 0`, every limit measure of total mass `H_0(F(R))` is a point mass at one corner `x` of
  the limiting box with `F(‖x - z‖₁) = F(R)`. -/
theorem saving_profile_classification {d : ℕ} (hd : 2 ≤ d) (N : ℕ → Fin d → ℕ)
    (s : ℕ → Vertex d) (a z : Fin d → ℝ) (hQ : ScaledBoxes N s a z)
    (g : ℕ → ℕ → ℕ) (M : ℕ → ℝ) (F : ℝ → ℝ) (hB : BudgetLimit N g M F)
    (α : Fin d → ℝ≥0∞) (hα : SideRatios N M α)
    (hE : ∃ σ : ℕ → Strategy d, LegalSequence N s g σ ∧ Escaping N s M σ) :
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
          μ = ENNReal.ofReal (savedMass α 0 (F (radius a z))) • Measure.dirac x) := by
  have E : Setting atTop N s a z g M F α := ⟨le_rfl, hQ, hB, hα⟩
  have hD := E.nice
  have ha : ∀ i, 0 ≤ a i := hQ.limit_nonneg
  obtain ⟨i0, hi0⟩ := hQ.macroscopic
  have hR := radius_pos ha z hi0
  have hFR := E.F_nonneg hR.le
  obtain ⟨σ₀, hσ₀, u, hu, hub⟩ := hE
  have hreal : ∀ μ ∈ deadlineProfiles a z α F, ∃ σ : ℕ → Strategy d,
      LegalSequence N s g σ ∧ Escaping N s M σ ∧ LimitAlong atTop N s M σ μ := fun μ hμ => by
    obtain ⟨σ, h1, h2⟩ := E.realize_profile hd hσ₀ hu hub hμ
    exact ⟨σ, h1.1, h1.escaping hu hub, h2⟩
  have heq : escapingLimits N s g M = deadlineProfiles a z α F := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro μ ⟨σ, hσ, hesc, φ, hφ, h1, h2⟩
      have hL : map φ atTop ≤ atTop := hφ.tendsto_atTop
      exact (E.mono hL).limit_mem_profiles hd hσ hesc ⟨h1, fun h => tendsto_map'_iff.2 (h2 h)⟩
    · intro μ hμ
      obtain ⟨σ, h1, h2, h3, h4⟩ := hreal μ hμ
      exact ⟨σ, h1, h2, id, strictMono_id, h3, h4⟩
  refine ⟨heq, hreal, fun σ hσ hesc ε hε => E.upper_bound hd hσ hesc hε, ?_, ?_⟩
  · obtain ⟨μ, hμ, hmass⟩ := exists_max_profile hD ha hR.le hFR hB.limit_monotone
    obtain ⟨σ, h1, h2, h3⟩ := hreal μ hμ
    refine ⟨σ, h1, h2, ?_⟩
    have h4 := E.mass_tendsto h3
    rwa [measureReal_def, hmass, ENNReal.toReal_ofReal (hD.savedMass_nonneg 0 hFR)] at h4
  · intro h0 μ hμ hmass
    rw [heq] at hμ
    exact profile_extremal hD hR.le h0 hB.limit_monotone hμ hmass

end SharpClassificationSavingProfilesUnrestricted
