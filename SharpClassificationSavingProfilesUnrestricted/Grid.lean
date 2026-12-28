/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.LimitMeasure
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Diffuse savings are impossible

The limiting box is covered by small balls around the points of a grid. Slightly larger windows
overlap at most `9 ^ d` times, so the total price of all balls is bounded. Balls of small mass are
cheap savings only if their mass is a small multiple of their price, and this removes every part
of the limit that is not carried by atoms. The same cover bounds the number of saved vertices.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction NNReal

variable {d : ℕ}

/-- Indices of the grid of mesh `η / 2` in the box with sides `a`. -/
noncomputable def grid (a : Fin d → ℝ) (η : ℝ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i => Finset.range (⌊a i / (η / 2)⌋₊ + 1)

/-- The grid point with index `k`. -/
noncomputable def gridPoint (η : ℝ) (k : Fin d → ℕ) : Fin d → ℝ := fun i => k i * (η / 2)

theorem gridPoint_mem {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) {η : ℝ} (hη : 0 < η) {k : Fin d → ℕ}
    (hk : k ∈ grid a η) : gridPoint η k ∈ Set.Icc 0 a := by
  refine ⟨fun i => by unfold gridPoint; simp only [Pi.zero_apply]; positivity, fun i => ?_⟩
  have h1 : k i ≤ ⌊a i / (η / 2)⌋₊ := by
    have := Fintype.mem_piFinset.1 hk i
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 this)
  have h2 := (Nat.le_floor_iff (div_nonneg (ha i) (by positivity))).1 h1
  exact (le_div_iff₀ (by positivity)).1 h2

theorem grid_cover {a : Fin d → ℝ} {η : ℝ} (hη : 0 < η) {y : Fin d → ℝ}
    (hy : y ∈ Set.Icc 0 a) : ∃ k ∈ grid a η, y ∈ Metric.closedBall (gridPoint η k) (η / 2) := by
  refine ⟨fun i => ⌊y i / (η / 2)⌋₊, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2
    (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)), ?_⟩
  · exact div_le_div_of_nonneg_right (hy.2 i) (by positivity)
  · rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
    intro i
    have h0 : 0 ≤ y i / (η / 2) := div_nonneg (hy.1 i) (by positivity)
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < η / 2)).1 (Nat.floor_le h0)
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < η / 2)).1
      (Nat.lt_floor_add_one (y i / (η / 2)))
    rw [Real.dist_eq, abs_le, gridPoint]
    constructor <;> nlinarith

theorem card_near_le (R : Finset ℕ) (c : ℝ) : (R.filter fun k : ℕ => |c - k| ≤ 4).card ≤ 9 := by
  rcases (R.filter fun k : ℕ => |c - k| ≤ 4).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · set m := (R.filter fun k : ℕ => |c - k| ≤ 4).min' h with hm
    have hsub : (R.filter fun k : ℕ => |c - k| ≤ 4) ⊆ Finset.Icc m (m + 8) := by
      intro k hk
      refine Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hk, ?_⟩
      have h1 := abs_le.1 (Finset.mem_filter.1 hk).2
      have h2 := abs_le.1 (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
      rw [← hm] at h2
      have : (k : ℝ) ≤ ((m + 8 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Icc]; omega

/-- Used in place of the overlap bound `3 ^ m` in Section 6. -/
theorem grid_overlap {N : Fin d → ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) {η : ℝ} (hη : 0 < η)
    {n : ℕ} (hn : 0 < n) (v : Vertex d) :
    ((grid a η).filter fun k => v ∈ window N a (gridPoint η k) n (2 * η * n)).card ≤ 9 ^ d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let R : Fin d → Finset ℕ := fun i => (Finset.range (⌊a i / (η / 2)⌋₊ + 1)).filter fun k : ℕ =>
    0 < a i → |(v i : ℝ) / n / (η / 2) - k| ≤ 4
  have h1 : ((grid a η).filter fun k => v ∈ window N a (gridPoint η k) n (2 * η * n)) ⊆
      Fintype.piFinset R := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2
      ⟨Fintype.mem_piFinset.1 hk1 i, fun hi => ?_⟩
    have h2 := (Finset.mem_filter.1 hk2).2 i hi
    have h3 : (v i : ℝ) / n / (η / 2) - k i =
        ((v i : ℝ) - gridPoint η k i * n) / (n * (η / 2)) := by
      unfold gridPoint; field_simp
    rw [h3, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n * (η / 2)),
      div_le_iff₀ (by positivity)]
    linarith
  refine (Finset.card_le_card h1).trans ?_
  rw [Fintype.card_piFinset]
  calc ∏ i, (R i).card ≤ ∏ _i : Fin d, 9 := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        fun i _ => by
          by_cases hi : 0 < a i
          · simp only [R, hi, forall_const]; exact card_near_le _ _
          · have h0 : a i = 0 := le_antisymm (not_lt.1 hi) (ha i)
            simp [R, h0]
    _ = _ := by simp

/-- The step from small balls to atoms in Section 6. -/
theorem tendsto_ball_atom (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν] (x : Fin d → ℝ) :
    Tendsto (fun m : ℕ => ν (Metric.closedBall x (1 / ((m : ℝ) + 1)))) atTop (𝓝 (ν {x})) := by
  have hinter : ⋂ m : ℕ, Metric.closedBall x (1 / ((m : ℝ) + 1)) = {x} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨Set.mem_iInter.2 fun m =>
      Metric.mem_closedBall_self (by positivity), fun y hy => ?_⟩
    rw [← dist_le_zero]
    exact ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      fun m => Metric.mem_closedBall.1 (Set.mem_iInter.1 hy m)
  rw [← hinter]
  refine tendsto_measure_iInter_atTop
    (fun m => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet) ?_
    ⟨0, measure_ne_top _ _⟩
  intro m m' hm
  exact Metric.closedBall_subset_closedBall
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm))

namespace Setting

variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞} {σ : ℕ → Strategy d}
  {ν : Measure (Fin d → ℝ)}

/-- The sum of the local bounds over the cover in Section 6. -/
theorem grid_price [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) (hν : LimitAlong L N s M σ ν)
    {η : ℝ} (hη : 0 < η) (hηa : ∀ i, 0 < a i → 8 * η ≤ a i) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ x ∈ Set.Icc 0 a, l1Dist x z + 3 * d * η + 2 * η ≤ U) (b : (Fin d → ℕ) → ℝ)
    (hb : ∀ k ∈ grid a η, b k = 0 ∨ (0 ≤ b k ∧
      savedMass α 0 (b k) < ν.real (Metric.closedBall (gridPoint η k) (η / 2)))) :
    ∑ k ∈ grid a η, b k ≤ 9 ^ d * (F U + 1) := by
  have ha : ∀ i, 0 ≤ a i := E.boxes.limit_nonneg
  have h1 : ∀ᶠ n : ℕ in L, ∀ k ∈ grid a η, b k * M n ≤
      (defended (σ n) ⌊U * n⌋₊ ∩ window (N n) a (gridPoint η k) n (2 * η * n)).card := by
    rw [Finset.eventually_all]
    intro k hk
    have hx := gridPoint_mem ha hη hk
    rcases hb k hk with h | ⟨h, h'⟩
    · refine Eventually.of_forall fun n => ?_
      rw [h, zero_mul]; positivity
    · filter_upwards [E.cost_core hd hσ hesc hν hx hη hηa ∅ (by simp) h (by simpa using h')]
        with n h2
      refine h2.le.trans (Nat.cast_le.2 (Finset.card_le_card ?_))
      exact Finset.inter_subset_inter (defended_mono (time_le n (hU _ hx))) le_rfl
  obtain ⟨n, h1, h2, h3, h4⟩ := (h1.and ((E.defended_le hσ hU0 one_pos).and
    (E.M_pos.and (E.ge 1)))).exists
  have hn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  set D := defended (σ n) ⌊U * n⌋₊ with hD
  have h5 : ∑ k ∈ grid a η, (D ∩ window (N n) a (gridPoint η k) n (2 * η * n)).card ≤
      D.card * 9 ^ d := by
    have h6 : ∀ k, (D ∩ window (N n) a (gridPoint η k) n (2 * η * n)).card =
        (D.filter fun v => v ∈ window (N n) a (gridPoint η k) n (2 * η * n)).card := fun k => by
      rw [Finset.filter_mem_eq_inter]
    simp only [h6]
    rw [show D.card * 9 ^ d = ∑ _v ∈ D, 9 ^ d by simp]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => grid_overlap (N := N n) ha hη hn v)
    exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun k v => v ∈ window (N n) a (gridPoint η k) n (2 * η * n))
  refine le_of_mul_le_mul_right ?_ h3
  calc (∑ k ∈ grid a η, b k) * M n = ∑ k ∈ grid a η, b k * M n := Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ grid a η, ((D ∩ window (N n) a (gridPoint η k) n (2 * η * n)).card : ℝ) :=
        Finset.sum_le_sum h1
    _ ≤ D.card * 9 ^ d := by exact_mod_cast h5
    _ ≤ (F U + 1) * M n * 9 ^ d := by gcongr; exact h2 _ le_rfl
    _ = _ := by ring

/-- Needed for a time horizon that serves all windows. -/
theorem exists_time (E : Setting L N s a z g M F α) : ∃ U : ℝ, 0 ≤ U ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ x ∈ Set.Icc 0 a, l1Dist x z + 3 * d * η + 2 * η ≤ U := by
  have ha : ∀ i, 0 ≤ a i := E.boxes.limit_nonneg
  have h0 : 0 ≤ ∑ i, (a i + |z i|) :=
    Finset.sum_nonneg fun i _ => add_nonneg (ha i) (abs_nonneg _)
  refine ⟨∑ i, (a i + |z i|) + 3 * d + 2, by positivity, fun η hη hη1 x hx => ?_⟩
  have h1 : l1Dist x z ≤ ∑ i, (a i + |z i|) := Finset.sum_le_sum fun i _ => by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (hx.1 i)]; exact hx.2 i
  have h2 : 3 * (d : ℝ) * η ≤ 3 * d := mul_le_of_le_one_right (by positivity) hη1
  linarith

/-- Needed to choose a small admissible mesh. -/
theorem exists_mesh (_E : Setting L N s a z g M F α) :
    ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ 1 ∧ ∀ i, 0 < a i → 8 * η0 ≤ a i := by
  have h : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ 1 ∧ ∀ i, 0 < a i → 8 * η ≤ a i := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine (eventually_le_nhds one_pos).and (eventually_all.2 fun i => ?_)
    by_cases hi : 0 < a i
    · filter_upwards [eventually_le_nhds (show (0 : ℝ) < a i / 8 by positivity)] with η h _
      linarith
    · simp [hi]
  obtain ⟨η, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨η, h2, h1.1, h1.2⟩

/-- **No diffuse savings.** The exclusion of diffuse savings in Section 6. -/
theorem no_diffuse [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) (hν : LimitAlong L N s M σ ν) :
    ν {x | ν.real {x} = 0} = 0 := by
  have := hν.1
  have hD := E.nice
  have ha : ∀ i, 0 ≤ a i := E.boxes.limit_nonneg
  obtain ⟨U, hU0, hU⟩ := E.exists_time
  obtain ⟨η0, hη0, hη1, hηa⟩ := E.exists_mesh
  set C := 9 ^ d * (F U + 1) with hC
  have hC0 : 0 < C := by have := E.F_nonneg hU0; positivity
  -- points whose ball of radius `1 / (m + 1)` has small mass
  let A : ℝ → ℕ → Set (Fin d → ℝ) := fun γ m =>
    {x | x ∈ Set.Icc 0 a ∧ ν.real (Metric.closedBall x (1 / ((m : ℝ) + 1))) ≤ γ}
  have hA : ∀ ε : ℝ, 0 < ε → ∃ γ > 0, ∀ m, ν.real (A γ m) ≤ ε := by
    intro ε hε
    obtain ⟨b0, hb0, hsmall⟩ := hD.savedMass_small (show 0 < ε / (2 * C) by positivity)
    refine ⟨savedMass α 0 b0, hD.savedMass_pos 0 hb0, fun m => ?_⟩
    set η := min η0 (1 / ((m : ℝ) + 1)) with hη
    have hηpos : 0 < η := lt_min hη0 (by positivity)
    set γ := savedMass α 0 b0 with hγ
    let mass : (Fin d → ℕ) → ℝ := fun k => ν.real (Metric.closedBall (gridPoint η k) (η / 2))
    -- half of the price of a light ball, and zero for the others
    have hex : ∀ k : Fin d → ℕ, ∃ b : ℝ, 0 ≤ b ∧ (mass k ≤ γ →
        mass k ≤ ε / C * b ∧ (b = 0 ∨ savedMass α 0 b < mass k)) ∧ (¬ mass k ≤ γ → b = 0) := by
      intro k
      by_cases hk : mass k ≤ γ
      · obtain ⟨b, hb, hbm⟩ := hD.savedMass_surjOn 0
          (show mass k ∈ Set.Ici 0 from measureReal_nonneg)
        have hb' : 0 ≤ b := hb
        have hbb0 : b ≤ b0 := by
          by_contra hcon
          push Not at hcon
          have := hD.savedMass_strictMonoOn 0 (Set.mem_Ici.2 hb0.le) hb hcon
          linarith
        refine ⟨b / 2, by positivity, fun _ => ⟨?_, ?_⟩, fun h => absurd hk h⟩
        · rw [← hbm]
          calc savedMass α 0 b ≤ ε / (2 * C) * b := hsmall b hb' hbb0
            _ = _ := by field_simp
        · rcases hb'.lt_or_eq with h | h
          · right
            rw [← hbm]
            exact hD.savedMass_strictMonoOn 0 (Set.mem_Ici.2 (by positivity)) hb (half_lt_self h)
          · left; rw [← h]; simp
      · exact ⟨0, le_rfl, fun h => absurd h hk, fun _ => rfl⟩
    choose b hb0' hb1 hb2 using hex
    have hprice := E.grid_price hd hσ hesc hν hηpos
      (fun i hi => (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (hηa i hi))
      hU0 (hU η hηpos ((min_le_left _ _).trans hη1)) b (fun k _ => by
        by_cases hk : mass k ≤ γ
        · rcases (hb1 k hk).2 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hb0' k, h⟩
        · exact Or.inl (hb2 k hk))
    set G := (grid a η).filter fun k => mass k ≤ γ with hG
    have hcov : A γ m ⊆ ⋃ k ∈ G, Metric.closedBall (gridPoint η k) (η / 2) := by
      rintro y ⟨hy, hym⟩
      obtain ⟨k, hk, hyk⟩ := grid_cover hηpos hy
      refine Set.mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk, ?_⟩, hyk⟩
      refine le_trans (measureReal_mono ?_) hym
      refine Metric.closedBall_subset_closedBall' ?_
      rw [dist_comm]
      have h1 := Metric.mem_closedBall.1 hyk
      have h2 : η ≤ 1 / ((m : ℝ) + 1) := min_le_right _ _
      linarith
    calc ν.real (A γ m) ≤ ν.real (⋃ k ∈ G, Metric.closedBall (gridPoint η k) (η / 2)) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ ∑ k ∈ G, mass k := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ G, ε / C * b k :=
          Finset.sum_le_sum fun k hk => (hb1 k (Finset.mem_filter.1 hk).2).1
      _ ≤ ∑ k ∈ grid a η, ε / C * b k := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun k _ _ => mul_nonneg (by positivity) (hb0' k)
      _ = ε / C * ∑ k ∈ grid a η, b k := (Finset.mul_sum _ _ _).symm
      _ ≤ ε / C * C := by gcongr
      _ = ε := by field_simp
  have hmain : ∀ ε : ℝ, 0 < ε → ν {x | ν.real {x} = 0} ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨γ, hγ, hAγ⟩ := hA ε hε
    have hmono : Monotone (A γ) := by
      intro m m' hm x hx
      refine ⟨hx.1, le_trans (measureReal_mono (Metric.closedBall_subset_closedBall ?_)) hx.2⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
    have hsub : {x | ν.real {x} = 0} ⊆ (Set.Icc 0 a)ᶜ ∪ ⋃ m, A γ m := by
      intro x hx
      by_cases hxa : x ∈ Set.Icc 0 a
      · right
        have ht := tendsto_ball_atom ν x
        have hx0 : ν {x} = 0 := by
          rcases (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hx with h; exact h
        rw [hx0] at ht
        obtain ⟨m, hm⟩ := (ht.eventually_lt_const (ENNReal.ofReal_pos.2 hγ)).exists
        refine Set.mem_iUnion.2 ⟨m, hxa, ?_⟩
        exact ENNReal.toReal_le_of_le_ofReal hγ.le hm.le
      · exact Or.inl hxa
    calc ν {x | ν.real {x} = 0} ≤ ν ((Set.Icc 0 a)ᶜ) + ν (⋃ m, A γ m) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = ⨆ m, ν (A γ m) := by rw [E.limit_support hν, zero_add, hmono.measure_iUnion]
      _ ≤ _ := iSup_le fun m => by
          rw [← ENNReal.ofReal_toReal (measure_ne_top ν (A γ m))]
          exact ENNReal.ofReal_le_ofReal (hAγ m)
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  rw [zero_add]
  simpa using hmain ε (by exact_mod_cast hε)

/-- The bound `|E_n| = O(P)` at the end of Section 5. -/
theorem saved_bounded [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in L,
      ((saved (N n) (s n) (σ n)).card : ℝ) ≤ C * (firstScale (N n) (M n) * M n) := by
  have ha : ∀ i, 0 ≤ a i := E.boxes.limit_nonneg
  obtain ⟨U, hU0, hU⟩ := E.exists_time
  obtain ⟨η, hη, hη1, hηa⟩ := E.exists_mesh
  set β := F U + 1 with hβ
  have hβ0 : 0 ≤ β := by have := E.F_nonneg hU0; linarith
  set C1 := savedMass α 0 (β + 1) + 1 with hC1
  have hC10 : 0 ≤ C1 := by have := E.nice.savedMass_nonneg 0 (by linarith : 0 ≤ β + 1); linarith
  refine ⟨(grid a η).card * C1, by positivity, ?_⟩
  have h1 : ∀ᶠ n : ℕ in L, ∀ k ∈ grid a η,
      ((defended (σ n) ⌊(l1Dist (gridPoint η k) z + 3 * d * η + 2 * η) * n⌋₊ ∩
        window (N n) a (gridPoint η k) n (2 * η * n)).card : ℝ) ≤ β * M n →
      ((saved (N n) (s n) (σ n) ∩ window (N n) a (gridPoint η k) n (η * n)).card : ℝ) ≤
        C1 * (firstScale (N n) (M n) * M n) := by
    rw [Finset.eventually_all]
    intro k hk
    simpa using E.local_bound hd hσ hesc (gridPoint_mem ha hη hk) hη hηa ∅ (by simp) hβ0 one_pos
  have h2 : ∀ᶠ n : ℕ in L, ∀ i, (N n i : ℝ) / n < a i + η / 2 := by
    rw [eventually_all]
    exact fun i => ((E.boxes.side_tendsto i).mono_left E.le).eventually_lt_const (by linarith)
  filter_upwards [h1, h2, E.defended_le hσ hU0 one_pos, E.ge 1] with n h1 h2 h3 h4
  have hn : (0 : ℝ) < n := by linarith
  have h5 : saved (N n) (s n) (σ n) ⊆ (grid a η).biUnion fun k =>
      saved (N n) (s n) (σ n) ∩ window (N n) a (gridPoint η k) n (η * n) := by
    intro v hv
    have hvb := (mem_saved.1 hv).1
    -- the nearest point of the limiting box
    obtain ⟨k, hk, hyk⟩ := grid_cover hη (y := fun i => min (a i) ((v i : ℝ) / n))
      ⟨fun i => le_min (ha i) (by positivity), fun i => min_le_left _ _⟩
    refine Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_inter.2 ⟨hv, Finset.mem_filter.2
      ⟨hvb, fun i _ => ?_⟩⟩⟩
    have h6 := (dist_le_pi_dist _ _ i).trans (Metric.mem_closedBall.1 hyk)
    rw [Real.dist_eq] at h6
    have h7 : (v i : ℝ) / n ≤ (N n i : ℝ) / n :=
      div_le_div_of_nonneg_right (Nat.cast_le.2 (mem_box.1 hvb i).le) hn.le
    have h8 : |(v i : ℝ) / n - gridPoint η k i| ≤ η := by
      have h9 := abs_le.1 h6
      have h10 := h2 i
      rw [abs_le]
      rcases min_cases (a i) ((v i : ℝ) / n) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at h9 <;>
        constructor <;> linarith
    have h11 : (v i : ℝ) - gridPoint η k i * n = ((v i : ℝ) / n - gridPoint η k i) * n := by
      field_simp
    rw [h11, abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_right h8 hn.le
  calc ((saved (N n) (s n) (σ n)).card : ℝ) ≤ ((∑ k ∈ grid a η,
        (saved (N n) (s n) (σ n) ∩ window (N n) a (gridPoint η k) n (η * n)).card : ℕ) : ℝ) :=
        Nat.cast_le.2 ((Finset.card_le_card h5).trans Finset.card_biUnion_le)
    _ = ∑ k ∈ grid a η, ((saved (N n) (s n) (σ n) ∩
        window (N n) a (gridPoint η k) n (η * n)).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _k ∈ grid a η, C1 * (firstScale (N n) (M n) * M n) := by
        refine Finset.sum_le_sum fun k hk => h1 k hk ?_
        refine le_trans (Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_left)) ?_
        exact h3 _ (time_le n (hU η hη hη1 _ (gridPoint_mem ha hη hk)))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Setting

end SharpClassificationSavingProfilesUnrestricted
