/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Density

/-!
# The extreme deadline profiles

Facts about `radius` and `deadlineProfiles` that do not involve the process. If the side limits are
nonnegative, the radius is attained at a corner. Under `NiceDensity α` and `0 ≤ F R`, where `R ≥ 0`
is the radius, a deadline profile has mass at most `H_0 (F R)`. If also `0 < F R` and `F` is
nondecreasing on `[0, ∞)`, only a point mass at a corner of full price has this mass.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction NNReal

variable {d : ℕ}

/-- In every coordinate the endpoint of `[0, a i]` that is farther from `z i`. -/
noncomputable def farCorner (a z : Fin d → ℝ) : Fin d → ℝ := fun i =>
  if |0 - z i| ≤ |a i - z i| then a i else 0

theorem farCorner_isCorner (a z : Fin d → ℝ) : IsCorner a (farCorner a z) := fun i => by
  unfold farCorner; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem farCorner_mem {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (z : Fin d → ℝ) :
    farCorner a z ∈ Set.Icc 0 a :=
  ⟨fun i => by rcases farCorner_isCorner a z i with h | h <;> rw [h]; exacts [le_rfl, ha i],
    fun i => by rcases farCorner_isCorner a z i with h | h <;> rw [h]; exact ha i⟩

theorem l1Dist_le_farCorner {a x : Fin d → ℝ} (z : Fin d → ℝ) (hx : x ∈ Set.Icc 0 a) :
    l1Dist x z ≤ l1Dist (farCorner a z) z := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 0 ≤ x i := hx.1 i
  have h2 : x i ≤ a i := hx.2 i
  have h3 : |x i - z i| ≤ max |0 - z i| |a i - z i| := by
    rw [abs_le]
    have h4 := neg_abs_le (0 - z i)
    have h5 := le_abs_self (a i - z i)
    have h6 := le_max_left |0 - z i| |a i - z i|
    have h7 := le_max_right |0 - z i| |a i - z i|
    constructor <;> linarith
  refine h3.trans (le_of_eq ?_)
  unfold farCorner
  split
  · rename_i h; exact max_eq_right h
  · rename_i h; exact max_eq_left (not_le.1 h).le

theorem radius_eq {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (z : Fin d → ℝ) :
    radius a z = l1Dist (farCorner a z) z :=
  IsGreatest.csSup_eq ⟨⟨_, farCorner_mem ha z, rfl⟩, by
    rintro _ ⟨x, hx, rfl⟩; exact l1Dist_le_farCorner z hx⟩

theorem l1Dist_le_radius {a x : Fin d → ℝ} (z : Fin d → ℝ) (hx : x ∈ Set.Icc 0 a) :
    l1Dist x z ≤ radius a z := by
  rw [radius_eq (fun i => (hx.1 i).trans (hx.2 i))]
  exact l1Dist_le_farCorner z hx

theorem l1Dist_nonneg (x z : Fin d → ℝ) : 0 ≤ l1Dist x z :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem radius_pos {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (z : Fin d → ℝ) {i : Fin d}
    (hi : 0 < a i) : 0 < radius a z := by
  rw [radius_eq ha]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => |farCorner a z i - z i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have h1 : a i ≤ |a i - z i| + |0 - z i| := by
    have := abs_sub (a i - z i) (0 - z i)
    rw [show a i - z i - (0 - z i) = a i by ring, abs_of_pos hi] at this
    exact this
  simp only [farCorner]
  split
  · rename_i h; linarith
  · rename_i h; have := not_le.1 h; linarith

theorem interiorCount_corner {a x : Fin d → ℝ} (h : IsCorner a x) : interiorCount a x = 0 := by
  unfold interiorCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i _ ⟨h1, h2⟩
  rcases h i with h3 | h3 <;> rw [h3] at h1 h2
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2

theorem isCorner_of_interiorCount {a x : Fin d → ℝ} (hx : x ∈ Set.Icc 0 a)
    (h : interiorCount a x = 0) : IsCorner a x := by
  intro i
  have h1 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h) (Finset.mem_univ i)
  rcases (hx.1 i).lt_or_eq with h2 | h2
  · rcases (hx.2 i).lt_or_eq with h3 | h3
    · exact absurd ⟨h2, h3⟩ h1
    · exact Or.inr h3
  · exact Or.inl h2.symm

section
variable {a z : Fin d → ℝ} {α : Fin d → ℝ≥0∞} {F : ℝ → ℝ} {X : Set (Fin d → ℝ)}
  {b : (Fin d → ℝ) → ℝ}

/-- The budget inequality at the radius `R`. -/
theorem total_cost (hXa : X ⊆ Set.Icc 0 a)
    (hF : ∀ r : ℝ, 0 ≤ r →
      ∑' x : {x // x ∈ X ∧ l1Dist x z ≤ r}, ENNReal.ofReal (b x) ≤ ENNReal.ofReal (F r))
    (hR : 0 ≤ radius a z) : ∑' x : X, ENNReal.ofReal (b x) ≤ ENNReal.ofReal (F (radius a z)) := by
  refine le_trans (le_of_eq ?_) (hF _ hR)
  exact (Equiv.subtypeEquivRight fun x => ⟨fun h => ⟨h, l1Dist_le_radius z (hXa h)⟩,
    fun h => h.1⟩ : X ≃ {x // x ∈ X ∧ l1Dist x z ≤ radius a z}).tsum_eq
      (fun x : {x // x ∈ X ∧ l1Dist x z ≤ radius a z} => ENNReal.ofReal (b x))

theorem cost_le (hXa : X ⊆ Set.Icc 0 a)
    (hF : ∀ r : ℝ, 0 ≤ r →
      ∑' x : {x // x ∈ X ∧ l1Dist x z ≤ r}, ENNReal.ofReal (b x) ≤ ENNReal.ofReal (F r))
    (hR : 0 ≤ radius a z) (hF0 : 0 ≤ F (radius a z)) (x : X) : b x ≤ F (radius a z) :=
  (ENNReal.ofReal_le_ofReal_iff hF0).1 ((ENNReal.le_tsum x).trans (total_cost hXa hF hR))

theorem profile_univ (μ : Measure (Fin d → ℝ)) (hμ : μ = Measure.sum fun x : X =>
      ENNReal.ofReal (savedMass α (interiorCount a x) (b x)) • Measure.dirac (x : Fin d → ℝ)) :
    μ Set.univ = ∑' x : X, ENNReal.ofReal (savedMass α (interiorCount a x) (b x)) := by
  rw [hμ, Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr fun x => by simp

/-- The bound on the total mass at the end of Section 6. -/
theorem profile_mass_le (hD : NiceDensity α) (hR : 0 ≤ radius a z) (hF0 : 0 ≤ F (radius a z))
    {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ deadlineProfiles a z α F) :
    μ Set.univ ≤ ENNReal.ofReal (savedMass α 0 (F (radius a z))) := by
  obtain ⟨X, b, _, hXa, hb, hF, hμ⟩ := hμ
  rw [profile_univ μ hμ]
  rcases hF0.lt_or_eq with h0 | h0
  · set B := F (radius a z) with hB
    have h1 : ∀ x : X, ENNReal.ofReal (savedMass α (interiorCount a x) (b x)) ≤
        ENNReal.ofReal (savedMass α 0 B / B) * ENNReal.ofReal (b x) := by
      intro x
      rw [← ENNReal.ofReal_mul (div_nonneg (hD.savedMass_nonneg 0 hF0) hF0)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hD.savedMass_le_mul (q := interiorCount a x) (hb x x.2) (cost_le hXa hF hR hF0 x)
      rw [div_mul_eq_mul_div, le_div_iff₀ h0]
      linarith
    calc _ ≤ ∑' x : X, ENNReal.ofReal (savedMass α 0 B / B) * ENNReal.ofReal (b x) :=
          ENNReal.tsum_le_tsum h1
      _ = ENNReal.ofReal (savedMass α 0 B / B) * ∑' x : X, ENNReal.ofReal (b x) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (savedMass α 0 B / B) * ENNReal.ofReal B := by
          gcongr; exact total_cost hXa hF hR
      _ = _ := by
          rw [← ENNReal.ofReal_mul (div_nonneg (hD.savedMass_nonneg 0 hF0) hF0)]
          congr 1; field_simp
  · have hXe : IsEmpty X := ⟨fun x => by
      have h1 := cost_le hXa hF hR hF0 x
      have h2 := hb x x.2
      linarith⟩
    simp

/-- **The extremal profiles.** The case of equality at the end of Section 6. -/
theorem profile_extremal (hD : NiceDensity α) (hR : 0 ≤ radius a z) (hF0 : 0 < F (radius a z))
    (hFm : MonotoneOn F (Set.Ici 0)) {μ : Measure (Fin d → ℝ)} (hμ : μ ∈ deadlineProfiles a z α F)
    (hmass : μ Set.univ = ENNReal.ofReal (savedMass α 0 (F (radius a z)))) :
    ∃ x : Fin d → ℝ, IsCorner a x ∧ F (l1Dist x z) = F (radius a z) ∧
      μ = ENNReal.ofReal (savedMass α 0 (F (radius a z))) • Measure.dirac x := by
  obtain ⟨X, b, _, hXa, hb, hF, hμ⟩ := hμ
  set B := F (radius a z) with hB
  have hH : 0 < savedMass α 0 B := hD.savedMass_pos 0 hF0
  rw [profile_univ μ hμ] at hmass
  have h1 : ∀ x : X, ENNReal.ofReal (savedMass α (interiorCount a x) (b x)) ≤
      ENNReal.ofReal (savedMass α 0 B / B) * ENNReal.ofReal (b x) := by
    intro x
    rw [← ENNReal.ofReal_mul (div_nonneg hH.le hF0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hD.savedMass_le_mul (q := interiorCount a x) (hb x x.2) (cost_le hXa hF hR hF0.le x)
    rw [div_mul_eq_mul_div, le_div_iff₀ hF0]
    linarith
  have h2 : ∑' x : X, ENNReal.ofReal (savedMass α 0 B / B) * ENNReal.ofReal (b x) ≤
      ENNReal.ofReal (savedMass α 0 B) := by
    rw [ENNReal.tsum_mul_left]
    calc _ ≤ ENNReal.ofReal (savedMass α 0 B / B) * ENNReal.ofReal B := by
          gcongr; exact total_cost hXa hF hR
      _ = _ := by
          rw [← ENNReal.ofReal_mul (div_nonneg hH.le hF0.le)]
          congr 1; field_simp
  -- every point has the full price and no interior coordinate
  have h3 : ∀ x : X, b x = B ∧ interiorCount a x = 0 := by
    intro x
    by_contra hcon
    have h4 : b x < B ∨ 0 < interiorCount a x := by
      by_contra h5
      push Not at h5
      exact hcon ⟨le_antisymm (cost_le hXa hF hR hF0.le x) h5.1, by omega⟩
    have h5 := hD.savedMass_lt_mul (hb x x.2) (cost_le hXa hF hR hF0.le x) h4
    have h6 : ENNReal.ofReal (savedMass α (interiorCount a x) (b x)) <
        ENNReal.ofReal (savedMass α 0 B / B) * ENNReal.ofReal (b x) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hH.le hF0.le)]
      refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos (div_pos hH hF0) (hb x x.2))).2 ?_
      rw [div_mul_eq_mul_div, lt_div_iff₀ hF0]
      linarith
    have h7 := ENNReal.tsum_lt_tsum (by rw [hmass]; exact ENNReal.ofReal_ne_top) h1 h6
    rw [hmass] at h7
    exact absurd h2 (not_le.2 h7)
  have hne : Nonempty X := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    rw [tsum_empty] at hmass
    exact absurd hmass.symm (ENNReal.ofReal_pos.2 hH).ne'
  obtain ⟨x⟩ := hne
  have huniq : ∀ y : X, y = x := by
    intro y
    by_contra hyx
    have h4 := (ENNReal.sum_le_tsum {y, x}).trans (total_cost hXa hF hR)
    rw [Finset.sum_pair hyx, (h3 y).1, (h3 x).1, ← ENNReal.ofReal_add hF0.le hF0.le,
      ENNReal.ofReal_le_ofReal_iff hF0.le] at h4
    linarith
  have hU : Unique X := ⟨⟨x⟩, huniq⟩
  have hxa := hXa x.2
  refine ⟨x, isCorner_of_interiorCount hxa (h3 x).2, ?_, ?_⟩
  · refine le_antisymm (hFm (l1Dist_nonneg _ _) hR (l1Dist_le_radius z hxa)) ?_
    have h4 := hF _ (l1Dist_nonneg (x : Fin d → ℝ) z)
    have h5 := (ENNReal.le_tsum
      (f := fun y : {y // y ∈ X ∧ l1Dist y z ≤ l1Dist (x : Fin d → ℝ) z} =>
      ENNReal.ofReal (b y)) ⟨x, x.2, le_rfl⟩).trans h4
    simp only [(h3 x).1] at h5
    by_contra hcon
    push Not at hcon
    exact absurd h5 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hF0).2 hcon))
  · rw [hμ]
    ext t ht
    rw [Measure.sum_apply _ ht, tsum_eq_single x fun y hy => absurd (huniq y) hy, (h3 x).1,
      (h3 x).2]

end

end SharpClassificationSavingProfilesUnrestricted
