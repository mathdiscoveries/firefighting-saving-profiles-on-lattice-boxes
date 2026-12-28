/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Necessity
public import SharpClassificationSavingProfilesUnrestricted.Profiles
public import SharpClassificationSavingProfilesUnrestricted.Realize

/-!
# Every deadline profile is a limit

Section 7 of the written proof. Finite lists with slack are realized by defending spheres, and the
savings are identified through the limits along ultrafilters. A diagonal choice over longer and
longer lists gives every deadline profile. The comparison of masses at the end replaces the metric
for weak convergence in the written proof.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction NNReal

variable {d : ℕ}

/-- `σ` is legal and copies the placements of `σ₀` before turn `u n`. -/
def Extends (N : ℕ → Fin d → ℕ) (s : ℕ → Vertex d) (g : ℕ → ℕ → ℕ) (u : ℕ → ℕ)
    (σ₀ σ : ℕ → Strategy d) : Prop :=
  LegalSequence N s g σ ∧ ∀ n, 1 ≤ n → ∀ t < u n, σ n t = σ₀ n t

/-- Needed so that every constructed sequence escapes. -/
theorem Extends.escaping {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {g : ℕ → ℕ → ℕ} {u : ℕ → ℕ}
    {σ₀ σ : ℕ → Strategy d} {M : ℕ → ℝ} (h : Extends N s g u σ₀ σ)
    (hu : (fun n => (u n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ))
    (hb : Tendsto (fun n => ((burning (N n) (s n) (σ₀ n) (u n)).card : ℝ) /
      (firstScale (N n) (M n) * M n)) atTop atTop) : Escaping N s M σ := by
  refine ⟨u, hu, hb.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [burning_congr (h.2 n hn) (u n) le_rfl]

namespace Setting

variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞} {σ : ℕ → Strategy d}
  {ν : Measure (Fin d → ℝ)}

/-- The convergence of the total masses, used to identify limits. -/
theorem mass_tendsto (E : Setting L N s a z g M F α) (hν : LimitAlong L N s M σ ν) :
    Tendsto (fun n => ((saved (N n) (s n) (σ n)).card : ℝ) / (firstScale (N n) (M n) * M n)) L
      (𝓝 (ν.real Set.univ)) := by
  have := hν.1
  have h := hν.2 (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [E.scale, E.M_pos] with n h1 h2
  have hP : 0 ≤ firstScale (N n) (M n) * M n := mul_nonneg (by linarith [h1.1]) h2.le
  rw [measureReal_def, savedMeasure_univ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 hP),
    ENNReal.toReal_natCast, div_eq_inv_mul]

/-- The bound (12) for the constructed strategies. -/
theorem atom_le [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) (hν : LimitAlong L N s M σ ν)
    {x : Fin d → ℝ} (hx : x ∈ Set.Icc 0 a) {b : ℝ} (hb : 0 ≤ b)
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in L, ∀ t,
      ((defended (σ n) t ∩ window (N n) a x n (2 * η * n)).card : ℝ) ≤ (b + ε) * M n) :
    ν.real {x} ≤ savedMass α (interiorCount a x) b := by
  by_contra hcon
  push Not at hcon
  have h1 : Tendsto (fun ε => savedMass α (interiorCount a x) (b + ε)) (𝓝[>] 0)
      (𝓝 (savedMass α (interiorCount a x) b)) := by
    refine (E.nice.savedMass_continuousOn _ b hb).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa using (tendsto_const_nhds (x := b)).add (tendsto_id (α := ℝ) (x := 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact add_nonneg hb (le_of_lt hε)
  obtain ⟨ε, h2, h3⟩ := ((h1.eventually_lt_const hcon).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := h3
  obtain ⟨η, h4, h5⟩ := ((E.atom_cost hd hσ hesc hν hx (by positivity : 0 ≤ b + ε) h2).and
    (hD ε hε)).exists
  obtain ⟨n, h6, h7⟩ := (h4.and h5).exists
  exact absurd (h7 _) (not_le.2 h6)

/-- **Finite lists with slack.** The strict case of Section 7. -/
theorem finite_good [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d) {σ₀ : ℕ → Strategy d}
    (hσ₀ : LegalSequence N s g σ₀) {u : ℕ → ℕ}
    (hu : (fun n => (u n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ))
    (hub : Tendsto (fun n => ((burning (N n) (s n) (σ₀ n) (u n)).card : ℝ) /
      (firstScale (N n) (M n) * M n)) atTop atTop)
    (X : Finset (Fin d → ℝ)) (hX : ∀ x ∈ X, x ∈ Set.Icc 0 a) (b : (Fin d → ℝ) → ℝ)
    (hb : ∀ x ∈ X, 0 < b x)
    (hF : ∀ x ∈ X, ∑ y ∈ X.filter (fun y => l1Dist y z ≤ l1Dist x z), b y < F (l1Dist x z))
    {ε : ℝ} (hε : 0 < ε) : ∃ σ : ℕ → Strategy d, Extends N s g u σ₀ σ ∧ ∀ᶠ n : ℕ in L,
      ((saved (N n) (s n) (σ n)).card : ℝ) ≤
        (∑ x ∈ X, savedMass α (interiorCount a x) (b x) + ε) * (firstScale (N n) (M n) * M n) ∧
      ∀ x ∈ X, (savedMass α (interiorCount a x) (b x) - ε) * (firstScale (N n) (M n) * M n) ≤
        ((saved (N n) (s n) (σ n) ∩ window (N n) a x n (ε * n)).card : ℝ) := by
  obtain ⟨i0, hi0⟩ := E.boxes.macroscopic
  have hD := E.nice
  have hC := countLimits_of_ratios E.ratios E.le E.boxes E.budget.scale_tendsto
    E.budget.scale_small hi0
  let x : Fin X.card → Fin d → ℝ := fun i => (X.equivFin.symm i : Fin d → ℝ)
  have hxX : ∀ i, x i ∈ X := fun i => (X.equivFin.symm i).2
  have hxinj : Function.Injective x := fun i j h => X.equivFin.symm.injective (Subtype.ext h)
  have hxsurj : ∀ y ∈ X, ∃ i, x i = y := fun y hy => ⟨X.equivFin ⟨y, hy⟩, by simp [x]⟩
  have himage : Finset.univ.image x = X := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact hxX i, hxsurj y⟩
  obtain ⟨σ, hσ, hpre, p, r, hp, hr, hball, hcount⟩ := realize_finite E.le E.boxes E.budget E.ratios
    hD hi0 hC hσ₀ hu x (fun i => hX _ (hxX i)) (fun i => b (x i)) (fun i => hb _ (hxX i)) (by
      intro i
      refine lt_of_le_of_lt (le_of_eq ?_) (hF _ (hxX i))
      refine Eq.trans ?_ (congrArg (fun Y : Finset (Fin d → ℝ) =>
        ∑ y ∈ Y.filter (fun y => l1Dist y z ≤ l1Dist (x i) z), b y) himage)
      rw [Finset.filter_image, Finset.sum_image fun i _ j _ h => hxinj h])
  have hext : Extends N s g u σ₀ σ := ⟨hσ, hpre⟩
  have hesc : Escaping N s M σ := hext.escaping hu hub
  -- vertices of a ball are close to the scaled centre
  have hnear : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in L, ∀ i, ∀ v : Vertex d, nd (p n i) v ≤ r n i →
      ∀ j, |(v j : ℝ) - x i j * n| ≤ η * n := by
    intro η hη
    have h1 : ∀ᶠ n : ℕ in L, ∀ i j, |(p n i j : ℝ) / n - x i j| < η / 2 := by
      rw [eventually_all]; intro i; rw [eventually_all]; intro j
      filter_upwards [Metric.tendsto_nhds.1 (hp i j) (η / 2) (half_pos hη)] with n h
      rwa [Real.dist_eq] at h
    have h2 : ∀ᶠ n : ℕ in L, ∀ i, (r n i : ℝ) / n < η / 2 := by
      rw [eventually_all]
      exact fun i => (hr i).eventually_lt_const (half_pos hη)
    filter_upwards [h1, h2, E.ge 1] with n h1 h2 h3 i v hv j
    have hn : (0 : ℝ) < n := by linarith
    have h4 : |(p n i j : ℝ) - v j| ≤ r n i := by
      refine le_trans ?_ (Nat.cast_le.2 hv)
      rw [nd_cast]
      exact Finset.single_le_sum (f := fun j => |(p n i j : ℝ) - v j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h5 : |(p n i j : ℝ) - x i j * n| ≤ η / 2 * n := by
      have h6 : (p n i j : ℝ) - x i j * n = ((p n i j : ℝ) / n - x i j) * n := by field_simp
      rw [h6, abs_mul, abs_of_pos hn]
      exact mul_le_mul_of_nonneg_right (h1 i j).le hn.le
    have h7 : (r n i : ℝ) ≤ η / 2 * n := ((div_lt_iff₀ hn).1 (h2 i)).le
    have h8 : (v j : ℝ) - x i j * n = ((p n i j : ℝ) - x i j * n) - ((p n i j : ℝ) - v j) := by ring
    rw [h8]
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨σ, hext, ?_⟩
  refine Eventually.and ?_ ?_
  · -- the upper bound, by a limit along an ultrafilter
    by_contra hcon
    rw [not_eventually] at hcon
    have hne : (L ⊓ 𝓟 {n | ¬ ((saved (N n) (s n) (σ n)).card : ℝ) ≤
        (∑ x ∈ X, savedMass α (interiorCount a x) (b x) + ε) *
          (firstScale (N n) (M n) * M n)}).NeBot := frequently_mem_iff_neBot.1 hcon
    set U := Ultrafilter.of (L ⊓ 𝓟 {n | ¬ ((saved (N n) (s n) (σ n)).card : ℝ) ≤
        (∑ x ∈ X, savedMass α (interiorCount a x) (b x) + ε) *
          (firstScale (N n) (M n) * M n)}) with hU
    have hUle := Ultrafilter.of_le (L ⊓ 𝓟 {n | ¬ ((saved (N n) (s n) (σ n)).card : ℝ) ≤
        (∑ x ∈ X, savedMass α (interiorCount a x) (b x) + ε) *
          (firstScale (N n) (M n) * M n)})
    have hUL : (U : Filter ℕ) ≤ L := hUle.trans inf_le_left
    have E' := E.mono hUL
    obtain ⟨ν, hν⟩ := E'.exists_limit hd hσ hesc
    have := hν.1
    -- the savings at every point
    have hatom : ∀ y ∈ Set.Icc 0 a, ν.real {y} ≤
        savedMass α (interiorCount a y) (if y ∈ X then b y else 0) := by
      intro y hy
      refine E'.atom_le hd hσ hesc hν hy (by split_ifs with h; exacts [(hb y h).le, le_rfl]) ?_
      intro δ hδ
      set δ' := δ / (X.card + 1) with hδ'
      have hδ'0 : 0 < δ' := by positivity
      have hsep : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, x i ≠ y → ∃ j, 0 < a j ∧ 3 * η < |x i j - y j| := by
        refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.2 fun i => ?_)
        by_cases hxy : x i = y
        · simp [hxy]
        · obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
          have hx' := hX _ (hxX i)
          have haj : 0 < a j := by
            by_contra hc
            have h0 : a j ≤ 0 := not_lt.1 hc
            exact hj ((le_antisymm ((hx'.2 j).trans h0) (hx'.1 j)).trans
              (le_antisymm ((hy.2 j).trans h0) (hy.1 j)).symm)
          have h3 : 0 < |x i j - y j| := abs_pos.2 (sub_ne_zero.2 hj)
          filter_upwards [eventually_lt_nhds (show (0 : ℝ) < |x i j - y j| / 3 by positivity)]
            with η h _
          exact ⟨j, haj, by linarith⟩
      filter_upwards [hsep, self_mem_nhdsWithin] with η hη1 hη2
      have hη : 0 < η := hη2
      filter_upwards [hUL (hnear η hη), hUL hball, E'.M_pos, E'.ge 1,
        hUL (eventually_all.2 fun i => hcount i δ' hδ'0),
        (hUL.trans E.le) (E.budget.prefix_small hu hδ'0)] with n h1 h2 h3 h4 h5 h6 t
      have hn : (0 : ℝ) < n := by linarith
      set Q := window (N n) a y n (2 * η * n) with hQ
      let Sp : Fin X.card → Finset (Vertex d) := fun i =>
        (box (N n)).filter fun v => nd (p n i) v = r n i
      have h7 : defended (σ n) t ∩ Q ⊆ (Finset.range (u n)).biUnion (σ₀ n) ∪
          (Finset.univ.filter fun i => x i = y).biUnion Sp := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := Finset.mem_inter.1 hv
        rcases Finset.mem_union.1 (h2.2 t hv1) with h | h
        · exact Finset.mem_union_left _ h
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, ?_, hi⟩)
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          by_contra hxy
          obtain ⟨j, haj, hj⟩ := hη1 i hxy
          have h8 := h1 i v (Finset.mem_filter.1 hi).2.le j
          have h9 := (Finset.mem_filter.1 hv2).2 j haj
          have h10 : |x i j - y j| * n ≤ 3 * η * n := by
            rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn]
            have h11 : (x i j - y j) * n = ((v j : ℝ) - y j * n) - ((v j : ℝ) - x i j * n) := by
              ring
            rw [h11]
            exact (abs_sub _ _).trans (by linarith)
          exact absurd (le_of_mul_le_mul_right h10 hn) (not_le.2 hj)
      have h8 : (((Finset.range (u n)).biUnion (σ₀ n)).card : ℝ) ≤ δ' * M n := by
        refine le_trans ?_ h6
        have h9 : ((Finset.range (u n)).biUnion (σ₀ n)).card ≤ ∑ t ∈ Finset.range (u n), g n t :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
            (hσ₀ n (by exact_mod_cast h4)).card_le t)
        exact_mod_cast h9
      have h9 : (((Finset.univ.filter fun i => x i = y).biUnion Sp).card : ℝ) ≤
          ((if y ∈ X then b y else 0) + X.card * δ') * M n := by
        by_cases hyX : y ∈ X
        · obtain ⟨i, hi⟩ := hxsurj y hyX
          have h10 : (Finset.univ.filter fun i => x i = y) = {i} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hxinj (h.trans hi.symm), fun h => h ▸ hi⟩
          rw [h10, Finset.singleton_biUnion, ite_eq_left hyX, ← hi]
          refine ((h5 i).1).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) h3.le)
          have h11 : (1 : ℝ) ≤ X.card := by
            exact_mod_cast Finset.card_pos.2 ⟨y, hyX⟩
          nlinarith
        · have h10 : (Finset.univ.filter fun i => x i = y) = ∅ := by
            refine Finset.filter_eq_empty_iff.2 fun i _ h => hyX (h ▸ hxX i)
          rw [h10, Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero, ite_eq_right hyX]
          positivity
      have h10 : ((defended (σ n) t ∩ Q).card : ℝ) ≤ ((Finset.range (u n)).biUnion (σ₀ n)).card +
          ((Finset.univ.filter fun i => x i = y).biUnion Sp).card := by
        exact_mod_cast (Finset.card_le_card h7).trans (Finset.card_union_le _ _)
      have h11 : δ' + X.card * δ' = δ := by rw [hδ']; field_simp; ring
      calc _ ≤ _ := h10
        _ ≤ δ' * M n + ((if y ∈ X then b y else 0) + X.card * δ') * M n := add_le_add h8 h9
        _ = ((if y ∈ X then b y else 0) + (δ' + X.card * δ')) * M n := by ring
        _ = _ := by rw [h11]
    have hcompl : ν (X : Set (Fin d → ℝ))ᶜ = 0 := by
      refine measure_mono_null (fun y hy => ?_) (measure_union_null (E'.limit_support hν)
        (E'.no_diffuse hd hσ hesc hν))
      by_cases hya : y ∈ Set.Icc 0 a
      · right
        have h1 := hatom y hya
        rw [ite_eq_right (by simpa using hy), hD.savedMass_zero] at h1
        exact le_antisymm h1 measureReal_nonneg
      · exact Or.inl hya
    have hmass : ν.real Set.univ ≤ ∑ x ∈ X, savedMass α (interiorCount a x) (b x) := by
      have h1 : ν.real Set.univ ≤ ν.real (X : Set (Fin d → ℝ)) + ν.real (X : Set (Fin d → ℝ))ᶜ := by
        rw [← Set.union_compl_self (X : Set (Fin d → ℝ))]
        exact measureReal_union_le _ _
      have h2 : ν.real (X : Set (Fin d → ℝ))ᶜ = 0 := by rw [measureReal_def, hcompl]; rfl
      have h3 : ν.real (X : Set (Fin d → ℝ)) ≤ ∑ y ∈ X, ν.real {y} := by
        have : (X : Set (Fin d → ℝ)) = ⋃ y ∈ X, {y} := by ext; simp
        rw [this]
        exact measureReal_biUnion_finset_le _ _
      have h4 : ∑ y ∈ X, ν.real {y} ≤ ∑ x ∈ X, savedMass α (interiorCount a x) (b x) :=
        Finset.sum_le_sum fun y hy => by
          have := hatom y (hX y hy)
          rwa [ite_eq_left hy] at this
      linarith
    have h1 := (E'.mass_tendsto hν).eventually_lt_const (lt_of_le_of_lt hmass
      (lt_add_of_pos_right _ hε))
    have h2 : ∀ᶠ n in (U : Filter ℕ), ¬ ((saved (N n) (s n) (σ n)).card : ℝ) ≤
        (∑ x ∈ X, savedMass α (interiorCount a x) (b x) + ε) *
          (firstScale (N n) (M n) * M n) := hUle.trans inf_le_right (mem_principal_self _)
    obtain ⟨n, h3, h4, h5, h6⟩ := (h1.and (h2.and (E'.scale.and E'.M_pos))).exists
    have hP : 0 < firstScale (N n) (M n) * M n := mul_pos (by linarith [h5.1]) h6
    exact h4 ((div_lt_iff₀ hP).1 h3).le
  · filter_upwards [hnear ε hε, hball, eventually_all.2 fun i => hcount i ε hε] with n h1 h2 h3 y hy
    obtain ⟨i, rfl⟩ := hxsurj y hy
    refine ((h3 i).2).trans (Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_))
    refine Finset.mem_inter.2 ⟨h2.1 i hv, ?_⟩
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨hv1, fun j _ => h1 i v hv2 j⟩

end Setting

end SharpClassificationSavingProfilesUnrestricted
