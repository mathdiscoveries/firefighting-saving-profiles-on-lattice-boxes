/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Density
public import SharpClassificationSavingProfilesUnrestricted.Iso
public import SharpClassificationSavingProfilesUnrestricted.Setting

/-!
# The sharp boundary bound at the first scale

Section 4 of the written proof in the limit. The sides of the boxes lie between `min(N_i, ⌊θ n⌋)`
and `N_i` for a fixed `θ > 0`. The set misses one of the two faces in a fixed macroscopic coordinate
and stays at least `⌊θ n⌋` away from both ends in every coordinate of `J`. It is cut at a median in
each coordinate of `J`, which reduces the bound to the one-sided bound `iso_reg` for the parts. This
replaces the centered compression of the written proof, and `iso_limit` is the bound (8) with
`q = |J|`.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

theorem outer_split {lo hi : Fin d → ℕ} (j : Fin d) (c : ℕ) (X : Finset (Vertex d)) :
    (outer (reg lo (Function.update hi j (c + 1))) (X.filter fun x => x j ≤ c)).card +
      (outer (reg (Function.update lo j (c + 1)) hi) (X.filter fun x => ¬ x j ≤ c)).card ≤
        (outer (reg lo hi ∪ reg lo (Function.update hi j (c + 1)) ∪
          reg (Function.update lo j (c + 1)) hi) X).card := by
  have h1 : ∀ w ∈ reg lo (Function.update hi j (c + 1)), w j ≤ c := fun w hw => by
    have := (mem_reg.1 hw j).2; rw [Function.update_self] at this; omega
  have h2 : ∀ w ∈ reg (Function.update lo j (c + 1)) hi, ¬ w j ≤ c := fun w hw => by
    have := (mem_reg.1 hw j).1; rw [Function.update_self] at this; omega
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
    · intro w hw
      obtain ⟨hw1, hw2, v, hv, hvw⟩ := mem_outer.1 hw
      refine mem_outer.2 ⟨by simp [hw1], fun h => hw2 (Finset.mem_filter.2 ⟨h, h1 w hw1⟩),
        v, (Finset.mem_filter.1 hv).1, hvw⟩
    · intro w hw
      obtain ⟨hw1, hw2, v, hv, hvw⟩ := mem_outer.1 hw
      refine mem_outer.2 ⟨by simp [hw1], fun h => hw2 (Finset.mem_filter.2 ⟨h, h2 w hw1⟩),
        v, (Finset.mem_filter.1 hv).1, hvw⟩
  · exact Finset.disjoint_left.2 fun w hw hw' =>
      h2 w (mem_outer.1 hw').1 (h1 w (mem_outer.1 hw).1)

/-- Bounds the imbalance of a cut, as the count of occupied lines does in (7). -/
theorem slice_le_outer {lo hi : Fin d → ℕ} (j : Fin d) (c : ℕ) {X : Finset (Vertex d)}
    (hX : X ⊆ reg lo hi) (hface : ∀ x ∈ X, x j + 1 < hi j) :
    (X.filter fun x => x j = c).card ≤ (outer (reg lo hi) X).card := by
  -- the last point of `X` on the line through `x`, moved by one
  have hex : ∀ x : Vertex d, ∃ k : ℕ, x ∈ X → x j ≤ k ∧ Function.update x j k ∈ X ∧
      Function.update x j (k + 1) ∉ X := by
    intro x
    by_cases hx : x ∈ X
    · let I := (Finset.range (hi j)).filter fun k => Function.update x j k ∈ X
      have hne : I.Nonempty := ⟨x j, by simp [I, hx, (mem_reg.1 (hX hx) j).2]⟩
      refine ⟨I.max' hne, fun _ => ⟨I.le_max' _ (by simp [I, hx, (mem_reg.1 (hX hx) j).2]),
        (Finset.mem_filter.1 (I.max'_mem hne)).2, fun h => ?_⟩⟩
      have h1 := (mem_reg.1 (hX h) j).2
      rw [Function.update_self] at h1
      have := I.le_max' (I.max' hne + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h⟩)
      omega
    · exact ⟨0, fun h => absurd h hx⟩
  choose k hk using hex
  refine Finset.card_le_card_of_injOn (fun x => Function.update x j (k x + 1)) ?_ ?_
  · intro x hx
    obtain ⟨hxX, _⟩ := Finset.mem_filter.1 hx
    obtain ⟨h1, h2, h3⟩ := hk x hxX
    refine mem_outer.2 ⟨mem_reg.2 fun i => ?_, h3, _, h2, j, ?_, fun i hi => ?_⟩
    all_goals beta_reduce
    · by_cases hi : i = j
      · subst hi
        have h4 := hface _ h2
        have h5 := mem_reg.1 (hX hxX) i
        rw [Function.update_self] at h4 ⊢
        omega
      · rw [Function.update_of_ne hi]; exact mem_reg.1 (hX hxX) i
    · simp
    · simp [Function.update_of_ne hi]
  · intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 hx).2
    have hy' := (Finset.mem_filter.1 hy).2
    funext i
    by_cases hi : i = j
    · rw [hi, hx', hy']
    · have := congrFun hxy i
      simpa [Function.update_of_ne hi] using this

theorem exists_median (j : Fin d) {X : Finset (Vertex d)} (hX : X.Nonempty) :
    ∃ c, (∃ x ∈ X, x j = c) ∧ X.card ≤ 2 * (X.filter fun x => x j ≤ c).card ∧
      2 * (X.filter fun x => x j < c).card ≤ X.card := by
  have hex : ∃ c, X.card ≤ 2 * (X.filter fun x => x j ≤ c).card := by
    refine ⟨X.sup fun x => x j, ?_⟩
    rw [Finset.filter_true_of_mem fun x hx => Finset.le_sup (f := fun x => x j) hx]
    omega
  have h1 := Nat.find_spec hex
  set c := Nat.find hex with hc
  have h2 : 2 * (X.filter fun x => x j < c).card ≤ X.card := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0]
    · have : ¬ X.card ≤ 2 * (X.filter fun x => x j ≤ c - 1).card :=
        Nat.find_min hex (Nat.sub_lt h0 one_pos)
      have h3 : (X.filter fun x => x j < c) = X.filter fun x => x j ≤ c - 1 :=
        Finset.filter_congr fun x _ => by omega
      rw [h3]; omega
  refine ⟨c, ?_, h1, h2⟩
  by_contra hcon
  push Not at hcon
  have h3 : (X.filter fun x => x j ≤ c) = X.filter fun x => x j < c :=
    Finset.filter_congr fun x hx => by have := hcon x hx; omega
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · rw [h3, h0] at h1
    simp at h1
    exact hX.ne_empty h1
  · refine Nat.find_min hex (Nat.sub_lt h0 one_pos) ?_
    have h4 : (X.filter fun x => x j ≤ c - 1) = X.filter fun x => x j ≤ c :=
      Finset.filter_congr fun x hx => by have := hcon x hx; omega
    show X.card ≤ 2 * (X.filter fun x => x j ≤ c - 1).card
    rw [h4]; exact h1

namespace Setting

variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞}

/-- The case `q = 0` of (8). -/
theorem iso_limit_zero [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hD : NiceDensity α) {i0 : Fin d} (hC : CountLimits L N M α i0) {θ : ℝ} (hθ : 0 < θ)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ n : ℕ in L, ∀ lo hi : Fin d → ℕ,
      (∀ i, lo i < hi i) → (∀ i, min (N n i) ⌊θ * n⌋₊ ≤ hi i - lo i) →
      (∀ i, hi i - lo i ≤ N n i) → ∀ X ⊆ reg lo hi,
      ((∀ v ∈ X, v i0 + 1 < hi i0) ∨ (∀ v ∈ X, lo i0 < v i0)) →
      (profileVolume α r - δ) * (firstScale (N n) (M n) * M n) ≤ X.card →
      (layerDensity α r - ε) * M n ≤ (outer (reg lo hi) X).card := by
  -- a slightly smaller radius
  obtain ⟨r', hr'0, hr'r, hr'A⟩ : ∃ r', 0 < r' ∧ r' < r ∧
      layerDensity α r - ε / 2 < layerDensity α r' := by
    have hc := (hD.cont r (Set.mem_Ici.2 hr.le)).eventually_const_lt
      (sub_lt_self (layerDensity α r) (half_pos hε))
    rw [nhdsWithin_eq_nhds.2 (Ici_mem_nhds hr)] at hc
    obtain ⟨r', h1, h2⟩ := (hc.filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsLT hr)).exists
    exact ⟨r', h2.1, h2.2, h1⟩
  have hVV := hD.volume_strictMonoOn (Set.mem_Ici.2 hr'0.le) (Set.mem_Ici.2 hr.le) hr'r
  have hVr' : 0 < profileVolume α r' := hD.volume_pos hr'0
  set δ := min ((profileVolume α r - profileVolume α r') / 2) (profileVolume α r / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ0, ?_⟩
  have hT1 : Tendsto (fun n => ((⌊r' * firstScale (N n) (M n)⌋₊ : ℕ) : ℝ) /
      firstScale (N n) (M n)) L (𝓝 r') :=
    (tendsto_nat_floor_mul_div_atTop hr'0.le).comp E.scale_top
  have hT2 : Tendsto (fun n => ((⌊r' * firstScale (N n) (M n)⌋₊ - 2 * (d - 1) : ℕ) : ℝ) /
      firstScale (N n) (M n)) L (𝓝 r') := by
    have h0 : Tendsto (fun n => ((2 * (d - 1) : ℕ) : ℝ) / firstScale (N n) (M n)) L (𝓝 0) :=
      tendsto_const_nhds.div_atTop E.scale_top
    have h1 := hT1.sub h0
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [E.scale_top.eventually_ge_atTop ((2 * (d - 1) : ℕ) / r')] with n hn
    rw [div_le_iff₀' hr'0] at hn
    rw [Nat.cast_sub (Nat.le_floor hn), sub_div]
  filter_upwards [(hC.ray_tendsto _ r' hr'0.le hT1).eventually_lt_const
      (show profileVolume α r' < profileVolume α r - δ by
        have := min_le_left ((profileVolume α r - profileVolume α r') / 2) (profileVolume α r / 2)
        linarith),
    (hC.lay_tendsto _ r' hr'0.le hT2).eventually_const_lt
      (show layerDensity α r - ε < layerDensity α r' by linarith),
    E.scale, E.M_pos, E.scale_le (show 0 < θ / (2 * r') by positivity), E.ge (4 / θ)]
    with n h1 h2 h3 h4 h5 h6 lo hi hlo hs1 hs2 X hXr hface hXc
  set T := firstScale (N n) (M n) with hT
  have hP : 0 < T * M n := mul_pos (by linarith [h3.1]) h4
  have hXpos : 0 < X.card := by
    have h7 : 0 < profileVolume α r - δ := by
      have := min_le_right ((profileVolume α r - profileVolume α r') / 2) (profileVolume α r / 2)
      linarith
    exact_mod_cast (mul_pos h7 hP).trans_le hXc
  obtain ⟨h, hh1, hh2⟩ := iso_reg hd lo hi hlo i0 X (Finset.card_pos.1 hXpos) hXr hface
  rw [div_lt_iff₀ hP] at h1
  rw [lt_div_iff₀ h4] at h2
  set h' := ⌊r' * T⌋₊ with hh'
  have h7 : h' < h + 2 * (d - 1) := by
    by_contra hcon
    push Not at hcon
    have h8 : X.card ≤ ray (N n) i0 h' :=
      (hh1.trans (ray_mono_side hs2 _ _)).trans (ray_mono _ _ hcon)
    have h9 : (X.card : ℝ) ≤ ray (N n) i0 h' := by exact_mod_cast h8
    linarith
  have h8 : h' - 2 * (d - 1) ≤ h := by omega
  have h9 : h' + 1 ≤ ⌊θ * n⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    have h10 : (h' : ℝ) ≤ r' * T := Nat.floor_le (by nlinarith [h3.1])
    have h11 : r' * T ≤ θ * n / 2 := by
      calc r' * T ≤ r' * (θ / (2 * r') * n) := by gcongr
        _ = _ := by field_simp
    rw [div_le_iff₀' hθ] at h6
    linarith
  have h10 : lay (N n) i0 (h' - 2 * (d - 1)) ≤ (outer (reg lo hi) X).card := by
    refine le_trans (le_of_eq ?_) ((lay_mono _ _ h8).trans hh2)
    refine ballCount_congr fun i => ?_
    by_cases hi : i = i0
    · simp [hi]
    · simp only [Function.update_of_ne hi]
      have := hs1 i; have := hs2 i
      omega
  exact h2.le.trans (by exact_mod_cast h10)

/-- **The sharp local boundary bound.** The uniform consequence (8) of the written proof. -/
theorem iso_limit [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hD : NiceDensity α) {i0 : Fin d} (hC : CountLimits L N M α i0) {θ : ℝ} (hθ : 0 < θ)
    (J : Finset (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ n : ℕ in L, ∀ lo hi : Fin d → ℕ,
      (∀ i, lo i < hi i) → (∀ i, min (N n i) ⌊θ * n⌋₊ ≤ hi i - lo i) →
      (∀ i, hi i - lo i ≤ N n i) → ∀ X ⊆ reg lo hi,
      ((∀ v ∈ X, v i0 + 1 < hi i0) ∨ (∀ v ∈ X, lo i0 < v i0)) →
      (∀ j ∈ J, ∀ v ∈ X, lo j + ⌊θ * n⌋₊ ≤ v j ∧ v j + ⌊θ * n⌋₊ < hi j) →
      (2 ^ J.card * profileVolume α r - δ) * (firstScale (N n) (M n) * M n) ≤ X.card →
      (2 ^ J.card * layerDensity α r - ε) * M n ≤ (outer (reg lo hi) X).card := by
  induction J using Finset.induction_on with
  | empty =>
    intro ε hε
    obtain ⟨δ, h1, h2⟩ := E.iso_limit_zero hd hD hC hθ hr hε
    refine ⟨δ, h1, h2.mono fun n h lo hi a1 a2 a3 X a4 a5 _ a7 => ?_⟩
    simpa using h lo hi a1 a2 a3 X a4 a5 (by simpa using a7)
  | insert j J hj ih =>
    intro ε hε
    obtain ⟨δ, hδ, h2⟩ := ih (ε / 2) (half_pos hε)
    have hV0 : 0 < profileVolume α r := hD.volume_pos hr
    set A' := 2 ^ (J.card + 1) * layerDensity α r with hA'
    have hA0 : 0 < A' := mul_pos (by positivity) (hD.density_pos hr)
    refine ⟨min δ (2 ^ (J.card + 1) * profileVolume α r / 2), lt_min hδ (by positivity), ?_⟩
    filter_upwards [h2, E.scale, E.M_pos, E.scale_top.eventually_ge_atTop (2 * A' / δ),
      E.ge (1 / θ)] with n h2 h3 h4 h5 h6 lo hi hlo hs1 hs2 X hXr hface hXJ hXc
    rw [Finset.card_insert_of_notMem hj] at hXc ⊢
    set T := firstScale (N n) (M n) with hT
    set w := ⌊θ * n⌋₊ with hw
    have hw1 : 1 ≤ w := Nat.le_floor (by rw [div_le_iff₀' hθ] at h6; simpa using h6)
    have hP : 0 < T * M n := mul_pos (by linarith [h3.1]) h4
    by_contra hcon
    push Not at hcon
    have hout : ((outer (reg lo hi) X).card : ℝ) < A' * M n := by
      exact hcon.trans_le (mul_le_mul_of_nonneg_right (by linarith) h4.le)
    have hXc1 : (2 ^ (J.card + 1) * profileVolume α r - δ) * (T * M n) ≤ X.card :=
      le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) hP.le) hXc
    have hXne : X.Nonempty := by
      rw [← Finset.card_pos]
      have h7 : 0 < 2 ^ (J.card + 1) * profileVolume α r -
          min δ (2 ^ (J.card + 1) * profileVolume α r / 2) := by
        have := min_le_right δ (2 ^ (J.card + 1) * profileVolume α r / 2)
        have : 0 < 2 ^ (J.card + 1) * profileVolume α r := by positivity
        linarith
      exact_mod_cast (mul_pos h7 hP).trans_le hXc
    obtain ⟨c, ⟨x0, hx0, hx0c⟩, hm1, hm2⟩ := exists_median j hXne
    have hc := hXJ j (Finset.mem_insert_self _ _) x0 hx0
    rw [hx0c] at hc
    set X1 := X.filter fun x => x j ≤ c with hX1
    set X2 := X.filter fun x => ¬ x j ≤ c with hX2
    have hcard : X1.card + X2.card = X.card := Finset.card_filter_add_card_filter_not _
    have hslice := slice_le_outer j c hXr fun x hx => by
      have := (hXJ j (Finset.mem_insert_self _ _) x hx).2; omega
    have hX1c : X1.card ≤ (X.filter fun x => x j < c).card + (X.filter fun x => x j = c).card := by
      rw [hX1, ← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases hx.2.lt_or_eq with h | h
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr ⟨hx.1, h⟩
      · exact Finset.disjoint_left.2 fun x hx hx' => by
          rw [Finset.mem_filter] at hx hx'; omega
    -- both parts have nearly half of the points
    have hMT : A' * M n ≤ δ / 2 * (T * M n) := by
      rw [div_le_iff₀ hδ] at h5
      nlinarith
    have hbig : ∀ Y : Finset (Vertex d), X.card ≤ 2 * Y.card + 2 * (outer (reg lo hi) X).card →
        (2 ^ J.card * profileVolume α r - δ) * (T * M n) ≤ Y.card := by
      intro Y hY
      have hY' : (X.card : ℝ) ≤ 2 * Y.card + 2 * (outer (reg lo hi) X).card := by exact_mod_cast hY
      rw [pow_succ] at hXc1
      nlinarith
    have hsub : reg lo (Function.update hi j (c + 1)) ⊆ reg lo hi := fun x hx =>
        mem_reg.2 fun i => by
      have := mem_reg.1 hx i
      by_cases hi' : i = j
      · subst hi'; rw [Function.update_self] at this; omega
      · rwa [Function.update_of_ne hi'] at this
    have hsub' : reg (Function.update lo j (c + 1)) hi ⊆ reg lo hi := fun x hx =>
        mem_reg.2 fun i => by
      have := mem_reg.1 hx i
      by_cases hi' : i = j
      · subst hi'; rw [Function.update_self] at this; omega
      · rwa [Function.update_of_ne hi'] at this
    have hsplit := outer_split (lo := lo) (hi := hi) j c X
    rw [Finset.union_eq_left.2 hsub, Finset.union_eq_left.2 hsub'] at hsplit
    have g1 := h2 lo (Function.update hi j (c + 1))
      (fun i => by
        by_cases hi' : i = j
        · subst hi'; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hi']; exact hlo i)
      (fun i => by
        by_cases hi' : i = j
        · subst hi'; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hi']; exact hs1 i)
      (fun i => by
        by_cases hi' : i = j
        · subst hi'; rw [Function.update_self]; have := hs2 i; omega
        · rw [Function.update_of_ne hi']; exact hs2 i)
      X1 (fun x hx => mem_reg.2 fun i => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        have := mem_reg.1 (hXr hx1) i
        by_cases hi' : i = j
        · subst hi'; rw [Function.update_self]; omega
        · rwa [Function.update_of_ne hi'])
      (by
        by_cases hi' : i0 = j
        · right
          intro v hv
          have := hXJ j (Finset.mem_insert_self _ _) v (Finset.mem_filter.1 hv).1
          rw [hi']; omega
        · rw [Function.update_of_ne hi']
          exact hface.imp (fun h v hv => h v (Finset.mem_filter.1 hv).1)
            fun h v hv => h v (Finset.mem_filter.1 hv).1)
      (fun i hi v hv => by
        have hi' : i ≠ j := fun h => hj (h ▸ hi)
        rw [Function.update_of_ne hi']
        exact hXJ i (Finset.mem_insert_of_mem hi) v (Finset.mem_filter.1 hv).1)
      (hbig X1 (by omega))
    have g2 := h2 (Function.update lo j (c + 1)) hi
      (fun i => by
        by_cases hi' : i = j
        · subst hi'; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hi']; exact hlo i)
      (fun i => by
        by_cases hi' : i = j
        · subst hi'; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hi']; exact hs1 i)
      (fun i => by
        by_cases hi' : i = j
        · subst hi'; rw [Function.update_self]; have := hs2 i; omega
        · rw [Function.update_of_ne hi']; exact hs2 i)
      X2 (fun x hx => mem_reg.2 fun i => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        have := mem_reg.1 (hXr hx1) i
        by_cases hi' : i = j
        · subst hi'; rw [Function.update_self]; omega
        · rwa [Function.update_of_ne hi'])
      (by
        by_cases hi' : i0 = j
        · left
          intro v hv
          have := hXJ j (Finset.mem_insert_self _ _) v (Finset.mem_filter.1 hv).1
          rw [hi']; omega
        · rw [Function.update_of_ne hi']
          exact hface.imp (fun h v hv => h v (Finset.mem_filter.1 hv).1)
            fun h v hv => h v (Finset.mem_filter.1 hv).1)
      (fun i hi v hv => by
        have hi' : i ≠ j := fun h => hj (h ▸ hi)
        rw [Function.update_of_ne hi']
        exact hXJ i (Finset.mem_insert_of_mem hi) v (Finset.mem_filter.1 hv).1)
      (hbig X2 (by omega))
    have g3 : ((outer (reg lo (Function.update hi j (c + 1))) X1).card : ℝ) +
        (outer (reg (Function.update lo j (c + 1)) hi) X2).card ≤ (outer (reg lo hi) X).card := by
      exact_mod_cast hsplit
    have g4 : (2 ^ (J.card + 1) * layerDensity α r - ε) * M n =
        (2 ^ J.card * layerDensity α r - ε / 2) * M n +
        (2 ^ J.card * layerDensity α r - ε / 2) * M n := by rw [pow_succ]; ring
    linarith

end Setting

end SharpClassificationSavingProfilesUnrestricted
