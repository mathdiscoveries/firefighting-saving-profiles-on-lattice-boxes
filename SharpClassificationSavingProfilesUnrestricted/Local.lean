/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Burn
public import SharpClassificationSavingProfilesUnrestricted.IsoLimit

/-!
# The local upper bound with a deadline

Section 5 of the written proof, for windows around one point `x` of the limiting box. Take the
hypotheses of the classification, a legal escaping sequence, and `η > 0` with `8 η ≤ a i` whenever
`a i > 0`. Choose `q` coordinates `j`, each with `3 η ≤ x j` and `x j + 3 η < a j`. Fix `β ≥ 0` and
`δ > 0`. For all large `n`, if at most `β M` vertices within width `2 η n` are defended by turn
`⌊(ρ_x + (3 d + 2) η) n⌋`, then the normalized savings within width `η n` are at most
`H_q(β + δ) + δ`. This is `local_bound` in `LocalBound`, and the lemmas on windows that it needs are
proved here.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

/-- The vertices of the box whose macroscopic coordinates are within `w` of those of `n x`. -/
noncomputable def window (N : Fin d → ℕ) (a x : Fin d → ℝ) (n : ℕ) (w : ℝ) : Finset (Vertex d) :=
  (box N).filter fun v => ∀ i, 0 < a i → |(v i : ℝ) - x i * n| ≤ w

/-- Lower ends of a window. -/
noncomputable def winLo (a x : Fin d → ℝ) (n : ℕ) (w : ℝ) : Fin d → ℕ := fun i =>
  if 0 < a i then ⌈x i * n - w⌉₊ else 0

/-- Upper ends of a window. -/
noncomputable def winHi (N : Fin d → ℕ) (a x : Fin d → ℝ) (n : ℕ) (w : ℝ) : Fin d → ℕ := fun i =>
  if 0 < a i then min (N i) (⌊x i * n + w⌋₊ + 1) else N i

theorem window_eq {N : Fin d → ℕ} {a x : Fin d → ℝ} {n : ℕ} {w : ℝ} (hx : ∀ i, 0 ≤ x i)
    (hw : 0 ≤ w) : reg (winLo a x n w) (winHi N a x n w) = window N a x n w := by
  ext v
  rw [mem_reg, window, Finset.mem_filter, mem_box, ← forall_and]
  refine forall_congr' fun i => ?_
  unfold winLo winHi
  by_cases hi : 0 < a i
  · have h0 : 0 ≤ x i * n + w := by have := hx i; positivity
    simp only [hi, ite_true, Nat.ceil_le, forall_const, lt_min_iff, Nat.lt_succ_iff,
      Nat.le_floor_iff h0, abs_le]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h1, by linarith⟩
  · simp [hi]

theorem window_mono {N : Fin d → ℕ} {a x : Fin d → ℝ} {n : ℕ} {w w' : ℝ} (h : w ≤ w') :
    window N a x n w ⊆ window N a x n w' := fun v hv => by
  rw [window, Finset.mem_filter] at *
  exact ⟨hv.1, fun i hi => (hv.2 i hi).trans h⟩

/-- Needed for the recurrence `unburnt_window_step`. -/
theorem window_step {N : Fin d → ℕ} {a x : Fin d → ℝ} {n : ℕ} {w : ℝ} {u v : Vertex d}
    (hv : v ∈ window N a x n (w - 1)) (huv : Adj v u) (hu : u ∈ box N) :
    u ∈ window N a x n w := by
  rw [window, Finset.mem_filter] at *
  refine ⟨hu, fun i hi => ?_⟩
  have h1 := hv.2 i hi
  have h2 : |(u i : ℝ) - v i| ≤ 1 := by
    obtain ⟨j, h3, h4⟩ := huv
    by_cases hij : i = j
    · subst hij
      rcases h3 with h3 | h3
      · rw [← h3]; simp
      · rw [← h3]; simp
    · simp [h4 i hij]
  calc |(u i : ℝ) - x i * n| = |((u i : ℝ) - v i) + ((v i : ℝ) - x i * n)| := by ring_nf
    _ ≤ 1 + (w - 1) := (abs_add_le _ _).trans (add_le_add h2 h1)
    _ = w := by ring

/-- Used to compare the cut estimates in nested windows. -/
theorem win_side_mono {N : Fin d → ℕ} {a x : Fin d → ℝ} {n : ℕ} {w w' : ℝ} (h : w ≤ w')
    (i : Fin d) : winHi N a x n w i - winLo a x n w i ≤ winHi N a x n w' i - winLo a x n w' i := by
  unfold winLo winHi
  by_cases hi : 0 < a i
  · simp only [hi, ite_true]
    have h1 : ⌈x i * n - w'⌉₊ ≤ ⌈x i * n - w⌉₊ := Nat.ceil_le_ceil (by linarith)
    have h2 : ⌊x i * n + w⌋₊ ≤ ⌊x i * n + w'⌋₊ := Nat.floor_le_floor (by linarith)
    omega
  · simp [hi]

/-- The recurrence (10) of the written proof. -/
theorem unburnt_window_step {N : Fin d → ℕ} {a x : Fin d → ℝ} {n : ℕ} {w : ℝ} {s : Vertex d}
    {σ : Strategy d} {t τ : ℕ} {w0 : ℝ} (hw : w ≤ w0) (ht : t ≤ τ) :
    (window N a x n (w - 1) \ burning N s σ (t + 1)).card ≤
      ((window N a x n w \ burning N s σ t).filter fun v => ∀ u ∈ box N, Adj v u →
        u ∈ window N a x n w \ burning N s σ t).card +
      (defended σ τ ∩ window N a x n w0).card := by
  refine le_trans (Finset.card_le_card fun v hv => ?_) (Finset.card_union_le _ _)
  rw [Finset.mem_sdiff] at hv
  have h1 := window_mono (by linarith : w - 1 ≤ w) hv.1
  have hvb : v ∈ box N := (Finset.mem_filter.1 h1).1
  have h2 : v ∈ window N a x n w \ burning N s σ t :=
    Finset.mem_sdiff.2 ⟨h1, fun h => hv.2 (burning_mono (Nat.le_succ t) h)⟩
  rw [Finset.mem_union, Finset.mem_filter]
  by_cases hD : v ∈ defended σ t
  · exact Or.inr (Finset.mem_inter.2 ⟨defended_mono ht hD, window_mono hw h1⟩)
  · refine Or.inl ⟨h2, fun u hu hvu => Finset.mem_sdiff.2 ⟨window_step hv.1 hvu hu, fun h => ?_⟩⟩
    exact hv.2 (burning_step h hvu.symm hvb hD)

namespace Setting

variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞}

/-- The distance bound for the points of `P(η)` in Section 5. -/
theorem window_near (E : Setting L N s a z g M F α) {x : Fin d → ℝ} (hx : x ∈ Set.Icc 0 a)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in L, ∀ v ∈ window (N n) a x n (2 * η * n),
      (nd (s n) v : ℝ) ≤ (l1Dist x z + 3 * d * η) * n := by
  have h1 : ∀ᶠ n : ℕ in L, ∀ i, |(s n i : ℝ) - z i * n| ≤ η * n := by
    rw [eventually_all]
    intro i
    have := (Metric.tendsto_nhds.1 (E.boxes.ignition_tendsto i) η hη).filter_mono E.le
    filter_upwards [this, E.ge 1] with n h h1
    have hn : (0 : ℝ) < n := by linarith
    rw [Real.dist_eq] at h
    have h2 : (s n i : ℝ) - z i * n = ((s n i : ℝ) / n - z i) * n := by field_simp
    rw [h2, abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_right h.le hn.le
  have h2 : ∀ᶠ n : ℕ in L, ∀ i, ¬ 0 < a i → (N n i : ℝ) ≤ 2 * η * n := by
    rw [eventually_all]
    intro i
    by_cases hi : 0 < a i
    · simp [hi]
    · have h0 : a i = 0 := le_antisymm (not_lt.1 hi) ((hx.1 i).trans (hx.2 i))
      have h3 := (E.boxes.side_tendsto i).mono_left E.le
      rw [h0] at h3
      filter_upwards [h3.eventually_lt_const (show (0 : ℝ) < 2 * η by linarith), E.ge 1]
        with n h h1 _
      exact ((div_lt_iff₀ (by linarith)).1 h).le
  filter_upwards [h1, h2, E.ge 1] with n h1 h2 h3 v hv
  rw [window, Finset.mem_filter] at hv
  rw [nd_cast, l1Dist]
  have hn : (0 : ℝ) < n := by linarith
  calc ∑ i, |(s n i : ℝ) - v i| ≤ ∑ i, (|x i - z i| * n + 3 * η * n) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h4 : |(v i : ℝ) - x i * n| ≤ 2 * η * n := by
          by_cases hi : 0 < a i
          · exact hv.2 i hi
          · have h0 : a i = 0 := le_antisymm (not_lt.1 hi) ((hx.1 i).trans (hx.2 i))
            have h5 : x i = 0 := le_antisymm (h0 ▸ hx.2 i) (hx.1 i)
            have h6 : (v i : ℝ) ≤ N n i := by exact_mod_cast (mem_box.1 hv.1 i).le
            rw [h5, zero_mul, sub_zero, abs_of_nonneg (by positivity)]
            exact h6.trans (h2 i hi)
        have h5 : |x i - z i| * n = |x i * n - z i * n| := by
          rw [← sub_mul, abs_mul, abs_of_pos hn]
        have h6 : (s n i : ℝ) - v i = ((s n i : ℝ) - z i * n) - ((v i : ℝ) - x i * n) -
          (x i * n - z i * n) := by ring
        rw [h6, h5]
        have h7 := abs_sub ((s n i : ℝ) - z i * n) ((v i : ℝ) - x i * n)
        have h8 := abs_sub (((s n i : ℝ) - z i * n) - ((v i : ℝ) - x i * n)) (x i * n - z i * n)
        have := h1 i
        linarith
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The bounds on the sides of the patches in Section 5. -/
theorem window_sides (E : Setting L N s a z g M F α) {x : Fin d → ℝ} (hx : x ∈ Set.Icc 0 a)
    {η : ℝ} (hη : 0 < η) (hηa : ∀ i, 0 < a i → 8 * η ≤ a i) : ∀ᶠ n : ℕ in L, ∀ w : ℝ,
      η * n ≤ w → ∀ i, min (N n i) (⌊η / 2 * n⌋₊ + 1) ≤
        winHi (N n) a x n w i - winLo a x n w i := by
  have h1 : ∀ᶠ n : ℕ in L, ∀ i, 0 < a i → (a i - η / 8) * n + 1 ≤ N n i := by
    rw [eventually_all]
    intro i
    filter_upwards [E.side_ge (show a i - η / 8 < a i by linarith)] with n h _ using h
  filter_upwards [h1, E.ge 1, E.ge (8 / η)] with n h1 h2 h3 w hw i
  have hn : (0 : ℝ) < n := by linarith
  unfold winLo winHi
  by_cases hi : 0 < a i
  · simp only [hi, ite_true]
    have h8 : 8 ≤ η * n := by rwa [div_le_iff₀' hη] at h3
    have hx0 : 0 ≤ x i * n := mul_nonneg (hx.1 i) hn.le
    have hxa : x i * n ≤ a i * n := mul_le_mul_of_nonneg_right (hx.2 i) hn.le
    have ha := h1 i hi
    have hηa' : 8 * η * n ≤ a i * n := mul_le_mul_of_nonneg_right (hηa i hi) hn.le
    set f := ⌊η / 2 * n⌋₊ with hf
    have hf1 : (f : ℝ) ≤ η / 2 * n := Nat.floor_le (by positivity)
    have hc : (⌈x i * n - w⌉₊ : ℝ) ≤ max 0 (x i * n - w + 1) := by
      rcases le_or_gt (x i * n - w) 0 with h | h
      · rw [Nat.ceil_eq_zero.2 h]; simp
      · exact (Nat.ceil_lt_add_one h.le).le.trans (le_max_right _ _)
    have hfl : x i * n + w < (⌊x i * n + w⌋₊ + 1 : ℕ) := by
      push_cast; exact Nat.lt_floor_add_one _
    set c := ⌈x i * n - w⌉₊ with hcdef
    set e := ⌊x i * n + w⌋₊ + 1 with he
    have k1 : c + (f + 1) ≤ N n i := by
      have : ((c + (f + 1) : ℕ) : ℝ) ≤ N n i := by
        push_cast
        rcases max_cases 0 (x i * n - w + 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hc <;> nlinarith
      exact_mod_cast this
    have k2 : c + (f + 1) ≤ e := by
      have : ((c + (f + 1) : ℕ) : ℝ) ≤ e := by
        push_cast at hfl ⊢
        rcases max_cases 0 (x i * n - w + 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hc <;> nlinarith
      exact_mod_cast this
    omega
  · simp [hi]

end Setting

end SharpClassificationSavingProfilesUnrestricted
