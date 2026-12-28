/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Grid

/-!
# Every limit is a deadline profile

The second half of Section 6 of the written proof, for `d ≥ 2`, the hypotheses in `Setting` and a
legal escaping sequence. A weak limit of its saved measures is a sum of atoms that satisfy the
budget inequality (13), so it belongs to `deadlineProfiles`. Limits exist along every ultrafilter
finer than `atTop` on which the side ratios converge to `α`, by the compactness of bounded measures
on a compact box.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction NNReal

variable {d : ℕ}

/-- Used to write a limit as a sum of point masses. -/
theorem eq_sum_dirac {ν : Measure (Fin d → ℝ)} {X : Set (Fin d → ℝ)} (hXc : X.Countable)
    (h0 : ν Xᶜ = 0) :
    ν = Measure.sum fun x : X => ν {(x : Fin d → ℝ)} • Measure.dirac (x : Fin d → ℝ) := by
  have hcount : Countable X := hXc.to_subtype
  ext t ht
  rw [Measure.sum_apply _ ht]
  have h1 : ν t = ν (⋃ x : X, t ∩ {(x : Fin d → ℝ)}) := by
    have h2 : ⋃ x : X, t ∩ {(x : Fin d → ℝ)} = t ∩ X := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, Subtype.exists]
      constructor
      · rintro ⟨x, hx, h3, rfl⟩; exact ⟨h3, hx⟩
      · rintro ⟨h3, h4⟩; exact ⟨y, h4, h3, rfl⟩
    rw [h2]
    exact (measure_inter_conull h0).symm
  rw [h1, measure_iUnion]
  · refine tsum_congr fun x => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ ht]
    by_cases hx : (x : Fin d → ℝ) ∈ t
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hx)]
      simp [hx]
    · rw [Set.inter_singleton_eq_empty.2 hx]
      simp [hx]
  · intro x y hxy
    refine Set.disjoint_left.2 fun p hp hp' => hxy (Subtype.ext ?_)
    exact hp.2.symm.trans hp'.2
  · exact fun x => ht.inter (measurableSet_singleton _)

namespace Setting

variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞} {σ : ℕ → Strategy d}
  {ν : Measure (Fin d → ℝ)}

/-- Needed to choose admissible windows around a point. -/
theorem small_radius (_E : Setting L N s a z g M F α) (x : Fin d → ℝ) : ∀ᶠ η : ℝ in 𝓝[>] 0,
    (∀ i, 0 < a i → 8 * η ≤ a i) ∧
      ∀ j ∈ Finset.univ.filter fun i => 0 < x i ∧ x i < a i, 3 * η ≤ x j ∧ x j + 3 * η < a j := by
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  refine (eventually_all.2 fun i => ?_).and ((Finset.eventually_all _).2 fun j hj => ?_)
  · by_cases hi : 0 < a i
    · filter_upwards [eventually_le_nhds (show (0 : ℝ) < a i / 8 by positivity)] with η h _
      linarith
    · simp [hi]
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hj).2
    filter_upwards [eventually_le_nhds (show (0 : ℝ) < x j / 3 by positivity),
      eventually_lt_nhds (show (0 : ℝ) < (a j - x j) / 3 by linarith)] with η h3 h4
    constructor <;> linarith

/-- The price of an atom, (12) of the written proof. -/
theorem atom_cost [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) (hν : LimitAlong L N s M σ ν)
    {x : Fin d → ℝ} (hx : x ∈ Set.Icc 0 a) {b : ℝ} (hb : 0 ≤ b)
    (hbν : savedMass α (interiorCount a x) b < ν.real {x}) : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in L,
      b * M n < (defended (σ n) ⌊(l1Dist x z + 3 * d * η + 2 * η) * n⌋₊ ∩
        window (N n) a x n (2 * η * n)).card := by
  have := hν.1
  filter_upwards [E.small_radius x, self_mem_nhdsWithin] with η h1 h2
  have hη : 0 < η := h2
  refine E.cost_core hd hσ hesc hν hx hη h1.1 _ h1.2 hb (hbν.trans_le ?_)
  exact measureReal_mono (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self (by positivity)))

/-- The budget inequality (13) of the written proof. -/
theorem finite_budget [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) (hν : LimitAlong L N s M σ ν)
    (X : Finset (Fin d → ℝ)) (b : (Fin d → ℝ) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hX : ∀ x ∈ X, x ∈ Set.Icc 0 a ∧ l1Dist x z ≤ r ∧ 0 < b x ∧
      savedMass α (interiorCount a x) (b x) ≤ ν.real {x}) : ∑ x ∈ X, b x ≤ F r := by
  have hD := E.nice
  -- a fixed fraction of the costs
  have key : ∀ θ : ℝ, 0 < θ → θ < 1 → θ * ∑ x ∈ X, b x ≤ F r := by
    intro θ hθ hθ1
    have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ X, ∀ᶠ n : ℕ in L, θ * b x * M n <
        (defended (σ n) ⌊(l1Dist x z + 3 * d * η + 2 * η) * n⌋₊ ∩
          window (N n) a x n (2 * η * n)).card := by
      rw [Finset.eventually_all]
      intro x hx
      obtain ⟨h2, h3, h4, h5⟩ := hX x hx
      refine E.atom_cost hd hσ hesc hν h2 (by positivity) (lt_of_lt_of_le ?_ h5)
      exact hD.savedMass_strictMonoOn _ (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 h4.le)
        (mul_lt_of_lt_one_left h4 hθ1)
    -- windows around different points are disjoint
    have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ i, 0 < a i ∧ 4 * η < |x i - y i| := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      rw [Finset.eventually_all]
      intro x hx
      rw [Finset.eventually_all]
      intro y hy
      by_cases hxy : x = y
      · simp [hxy]
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
        have hx' := (hX x hx).1
        have hy' := (hX y hy).1
        have hai : 0 < a i := by
          by_contra hcon
          have h0 : a i ≤ 0 := not_lt.1 hcon
          exact hi ((le_antisymm ((hx'.2 i).trans h0) (hx'.1 i)).trans
            (le_antisymm ((hy'.2 i).trans h0) (hy'.1 i)).symm)
        have h3 : 0 < |x i - y i| := abs_pos.2 (sub_ne_zero.2 hi)
        filter_upwards [eventually_lt_nhds (show (0 : ℝ) < |x i - y i| / 4 by positivity)]
          with η h _
        exact ⟨i, hai, by linarith⟩
    have h3 : ∀ᶠ η : ℝ in 𝓝[>] 0, θ * ∑ x ∈ X, b x ≤ F (r + (3 * d + 2) * η) + η := by
      filter_upwards [h1, h2, self_mem_nhdsWithin] with η h1 h2 h3
      have hη : 0 < η := h3
      have hU : 0 ≤ r + (3 * d + 2) * η := by positivity
      obtain ⟨n, h4, h5, h6, h7⟩ := (((Finset.eventually_all _).2 h1).and
        ((E.defended_le hσ hU hη).and (E.M_pos.and (E.ge 1)))).exists
      have hn : (0 : ℝ) < n := by linarith
      set D := defended (σ n) ⌊(r + (3 * d + 2) * η) * n⌋₊ with hDdef
      have h8 : ∑ x ∈ X, (D ∩ window (N n) a x n (2 * η * n)).card ≤ D.card := by
        rw [← Finset.card_biUnion]
        · exact Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_left)
        · intro x hx y hy hxy
          refine Finset.disjoint_left.2 fun v hv hv' => ?_
          obtain ⟨i, hi, h9⟩ := h2 x hx y hy hxy
          have h10 := (Finset.mem_filter.1 (Finset.mem_inter.1 hv).2).2 i hi
          have h11 := (Finset.mem_filter.1 (Finset.mem_inter.1 hv').2).2 i hi
          have h12 : |x i - y i| * n ≤ 4 * η * n := by
            rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn]
            have h13 : (x i - y i) * n = ((v i : ℝ) - y i * n) - ((v i : ℝ) - x i * n) := by ring
            rw [h13]
            exact (abs_sub _ _).trans (by linarith)
          exact absurd (le_of_mul_le_mul_right h12 hn) (not_le.2 h9)
      refine le_of_mul_le_mul_right ?_ h6
      calc (θ * ∑ x ∈ X, b x) * M n = ∑ x ∈ X, θ * b x * M n := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ x ∈ X, ((D ∩ window (N n) a x n (2 * η * n)).card : ℝ) := by
            refine Finset.sum_le_sum fun x hx => (h4 x hx).le.trans (Nat.cast_le.2 ?_)
            refine Finset.card_le_card (Finset.inter_subset_inter (defended_mono ?_) le_rfl)
            refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right ?_ hn.le)
            have := (hX x hx).2.1
            linarith
        _ ≤ D.card := by exact_mod_cast h8
        _ ≤ _ := h5 _ le_rfl
    have h4 : Tendsto (fun η : ℝ => F (r + (3 * d + 2) * η) + η) (𝓝[>] 0) (𝓝 (F r + 0)) := by
      refine Tendsto.add ?_ (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      refine (E.budget.limit_continuous r hr).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have : Continuous fun η : ℝ => r + (3 * d + 2) * η := by fun_prop
        simpa using this.tendsto 0
      · filter_upwards [self_mem_nhdsWithin] with η hη
        have : 0 < η := hη
        exact Set.mem_Ici.2 (by positivity)
    rw [add_zero] at h4
    exact ge_of_tendsto h4 h3
  have h5 : Tendsto (fun θ : ℝ => θ * ∑ x ∈ X, b x) (𝓝[<] 1) (𝓝 (1 * ∑ x ∈ X, b x)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
  rw [one_mul] at h5
  refine le_of_tendsto h5 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
  exact key θ hθ.1 hθ.2

/-- **Necessity.** The conclusion of Section 6. -/
theorem limit_mem_profiles [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) (hν : LimitAlong L N s M σ ν) :
    ν ∈ deadlineProfiles a z α F := by
  have := hν.1
  have hD := E.nice
  set X : Set (Fin d → ℝ) := {x | 0 < ν {x}} with hX
  have hXc : X.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (fun x => measurableSet_singleton x) fun x y hxy => Set.disjoint_singleton.2 hxy
  have hXa : X ⊆ Set.Icc 0 a := by
    intro x hx
    by_contra hcon
    have h1 : ν {x} ≤ ν (Set.Icc 0 a)ᶜ := measure_mono (Set.singleton_subset_iff.2 hcon)
    rw [E.limit_support hν] at h1
    exact absurd hx (not_lt.2 h1)
  have hex : ∀ x : Fin d → ℝ, ∃ b : ℝ, 0 ≤ b ∧
      savedMass α (interiorCount a x) b = ν.real {x} := fun x => by
    obtain ⟨b, hb, h⟩ := hD.savedMass_surjOn (interiorCount a x)
      (show ν.real {x} ∈ Set.Ici 0 from measureReal_nonneg)
    exact ⟨b, hb, h⟩
  choose b hb0 hb using hex
  have hbpos : ∀ x ∈ X, 0 < b x := fun x hx => by
    refine lt_of_le_of_ne (hb0 x) fun h => ?_
    have h1 := hb x
    rw [← h, hD.savedMass_zero] at h1
    exact absurd ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h1.symm) (ne_of_gt hx)
  refine ⟨X, b, hXc, hXa, hbpos, fun r hr => ?_, ?_⟩
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun S => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hb0 _]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := E.finite_budget hd hσ hesc hν (S.image Subtype.val) b hr (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨hXa y.2.1, y.2.2, hbpos _ y.2.1, (hb _).le⟩)
    rwa [Finset.sum_image fun x _ y _ h => Subtype.ext h] at h1
  · have h0 : ν Xᶜ = 0 := by
      refine measure_mono_null (fun x hx => ?_) (E.no_diffuse hd hσ hesc hν)
      have : ν {x} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hx)
      simp [measureReal_def, this]
    refine (eq_sum_dirac hXc h0).trans ?_
    congr 1
    funext x
    rw [hb, ofReal_measureReal]

/-- The compactness step of Section 6. -/
theorem exists_limit {U : Ultrafilter ℕ} (E : Setting (U : Filter ℕ) N s a z g M F α) (hd : 2 ≤ d)
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) :
    ∃ ν : Measure (Fin d → ℝ), LimitAlong (U : Filter ℕ) N s M σ ν := by
  obtain ⟨C, hC0, hC⟩ := E.saved_bounded hd hσ hesc
  obtain ⟨B, hB1, hB⟩ := E.sides
  let μ : ℕ → FiniteMeasure (Fin d → ℝ) := fun n =>
    ⟨savedMeasure (N n) (s n) (σ n) n (M n), inferInstance⟩
  set K : Set (Fin d → ℝ) := Set.Icc 0 fun _ => B with hK
  have hcomp := isCompact_setOfPred_finiteMeasure_le_of_isCompact (E := Fin d → ℝ) C.toNNReal
    (isCompact_Icc : IsCompact K)
  have hmem : ∀ᶠ n in (U : Filter ℕ), μ n ∈ {μ : FiniteMeasure (Fin d → ℝ) |
      μ.mass ≤ C.toNNReal ∧ μ Kᶜ = 0} := by
    filter_upwards [hC, hB, E.scale, E.M_pos, E.ge 1] with n h1 h2 h3 h4 h5
    have hn : (0 : ℝ) < n := by linarith
    have hP : 0 < firstScale (N n) (M n) * M n := mul_pos (by linarith [h3.1]) h4
    constructor
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      change savedMeasure (N n) (s n) (σ n) n (M n) Set.univ ≤ ENNReal.ofReal C
      rw [savedMeasure_univ, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hP.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_le_iff₀ hP]
      linarith
    · rw [FiniteMeasure.null_iff_toMeasure_null]
      change savedMeasure (N n) (s n) (σ n) n (M n) Kᶜ = 0
      rw [savedMeasure, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
      intro v hv
      rw [Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl, Set.indicator_of_notMem]
      rw [Set.notMem_compl_iff]
      refine ⟨fun i => by positivity, fun i => ?_⟩
      rw [div_le_iff₀ hn]
      exact (Nat.cast_le.2 (mem_box.1 (mem_saved.1 hv).1 i).le).trans (h2 i)
  obtain ⟨ν, _, hν⟩ := hcomp.ultrafilter_le_nhds (U.map μ) (le_principal_iff.2 hmem)
  refine ⟨ν, inferInstance, ?_⟩
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (show Tendsto μ U (𝓝 ν) from hν)

end Setting

end SharpClassificationSavingProfilesUnrestricted
