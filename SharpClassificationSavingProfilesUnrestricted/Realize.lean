/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Spheres
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Realizing a finite list of points and costs

Section 7 of the written proof for a finite list whose budget inequalities are strict. After a
common prefix the strategy defends spheres around the chosen points in the order of their
deadlines. The balls inside the spheres are saved and nothing else is defended.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

/-! ### Scheduling -/

/-- The enumeration of the jobs in the order of their deadlines. -/
theorem exists_rank {ι : Type*} (J : Finset ι) (dl : ι → ℕ) :
    ∃ ρ : ι → ℕ, Set.InjOn ρ J ∧ ∀ j ∈ J, ρ j < (J.filter fun i => dl i ≤ dl j).card := by
  induction J using Finset.induction_on_max_value dl with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a s ha hmax ih =>
    obtain ⟨ρ, h1, h2⟩ := ih
    have h3 : ∀ j ∈ s, ρ j < s.card := fun j hj =>
      (h2 j hj).trans_le (Finset.card_le_card (Finset.filter_subset _ _))
    have hne : ∀ j ∈ s, j ≠ a := fun j hj h => ha (h ▸ hj)
    refine ⟨Function.update ρ a s.card, ?_, ?_⟩
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_insert] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · rfl
      · rw [Function.update_self, Function.update_of_ne (hne j hj)] at hij
        have := h3 j hj
        omega
      · rw [Function.update_self, Function.update_of_ne (hne i hi)] at hij
        have := h3 i hi
        omega
      · rw [Function.update_of_ne (hne j hj), Function.update_of_ne (hne i hi)] at hij
        exact h1 hi hj hij
    · intro j hj
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · rw [Function.update_self, Finset.filter_true_of_mem, Finset.card_insert_of_notMem ha]
        · omega
        · intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact le_rfl
          · exact hmax i hi
      · rw [Function.update_of_ne (hne j hj)]
        exact (h2 j hj).trans_le (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.subset_insert _ _)))

/-- The scheduling step of Section 7. -/
theorem exists_schedule {ι : Type*} (J : Finset ι) (dl : ι → ℕ) (g : ℕ → ℕ) (u : ℕ)
    (h : ∀ j ∈ J, (J.filter fun i => dl i ≤ dl j).card + ∑ t ∈ Finset.range u, g t ≤
      ∑ t ∈ Finset.range (dl j + 1), g t) :
    ∃ π : ℕ → Finset ι, (∀ t, (π t).card ≤ g t) ∧ (∀ t, π t ⊆ J) ∧
      ∀ j ∈ J, ∃ t ≤ dl j, u ≤ t ∧ j ∈ π t := by
  obtain ⟨ρ, h1, h2⟩ := exists_rank J dl
  set G : ℕ → ℕ := fun t => ∑ t' ∈ Finset.range t, g t' with hG
  have hGm : Monotone G := fun a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hGs : ∀ t, G (t + 1) = G t + g t := fun t => Finset.sum_range_succ _ _
  refine ⟨fun t => J.filter fun j => G t ≤ G u + ρ j ∧ G u + ρ j < G (t + 1), fun t => ?_,
    fun t => Finset.filter_subset _ _, fun j hj => ?_⟩
  · have : g t = (Finset.Ico (G t) (G (t + 1))).card := by rw [Nat.card_Ico, hGs]; omega
    rw [this]
    refine Finset.card_le_card_of_injOn (fun j => G u + ρ j) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      exact Finset.mem_coe.2 (Finset.mem_Ico.2 hj.2)
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_filter] at hi hj
      exact h1 hi.1 hj.1 (by simpa using hij)
  · have hex : ∃ t, G u + ρ j < G (t + 1) := by
      refine ⟨dl j, ?_⟩
      have h3 := h j hj
      have h4 := h2 j hj
      change _ + G u ≤ G (dl j + 1) at h3
      omega
    refine ⟨Nat.find hex, Nat.find_min' hex ?_, ?_, Finset.mem_filter.2 ⟨hj, ?_,
      Nat.find_spec hex⟩⟩
    · have h3 := h j hj
      have h4 := h2 j hj
      change _ + G u ≤ G (dl j + 1) at h3
      omega
    · by_contra hlt
      push Not at hlt
      have h5 := Nat.find_spec hex
      have h6 : G (Nat.find hex + 1) ≤ G u := hGm hlt
      omega
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0]; simp [hG]
      · have h5 := Nat.find_min hex (Nat.sub_lt h0 one_pos)
        rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h5
        omega

/-! ### One box -/

variable {d : ℕ}

/-- The construction of Section 7 in one box. -/
theorem realize_one {N : Fin d → ℕ} {s : Vertex d} {g : ℕ → ℕ} {σ₀ : Strategy d}
    (hs : s ∈ box N) (h0 : IsLegal N s g σ₀) (u : ℕ) {m : ℕ} (p : Fin m → Vertex d)
    (r dl : Fin m → ℕ) (key : Fin m → ℝ)
    (hcap : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => key j ≤ key i),
        ((box N).filter fun v => nd (p j) v = r j).card + ∑ t ∈ Finset.range u, g t ≤
          ∑ t ∈ Finset.range (dl i + 1), g t)
    (hfar : ∀ i, dl i + r i < nd s (p i)) :
    ∃ σ : Strategy d, IsLegal N s g σ ∧ (∀ t < u, σ t = σ₀ t) ∧
      (∀ i, ((box N).filter fun v => nd (p i) v ≤ r i) ⊆ saved N s σ) ∧
      ∀ t, defended σ t ⊆ (Finset.range u).biUnion σ₀ ∪
        Finset.univ.biUnion fun i => (box N).filter fun v => nd (p i) v = r i := by
  set J : Finset (Σ _ : Fin m, Vertex d) :=
    Finset.univ.sigma fun i => (box N).filter fun v => nd (p i) v = r i with hJ
  obtain ⟨π, h1, h2, h3⟩ := exists_schedule J (fun x => dl x.1) g u (by
    intro j hj
    -- among the points due by this deadline take the one with the largest key
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun i => dl i ≤ dl j.1) key ⟨j.1, by simp⟩
    rw [Finset.mem_filter] at hi
    have h4 : (J.filter fun x => dl x.1 ≤ dl j.1).card ≤
        ∑ k ∈ Finset.univ.filter (fun k => key k ≤ key i),
          ((box N).filter fun v => nd (p k) v = r k).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card fun x hx => ?_
      rw [Finset.mem_filter, hJ, Finset.mem_sigma] at hx
      exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hmax x.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx.2⟩)⟩, hx.1.2⟩
    have h5 : ∑ t ∈ Finset.range (dl i + 1), g t ≤ ∑ t ∈ Finset.range (dl j.1 + 1), g t :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have := hcap i
    omega)
  set plan : Strategy d := fun t => if t < u then σ₀ t else (π t).image Sigma.snd with hplan
  have hleg : IsLegal N s g (repair N s plan) := repair_legal fun t => by
    rw [hplan]
    dsimp only
    split_ifs
    · exact h0.card_le t
    · exact Finset.card_image_le.trans (h1 t)
  have hsph : ∀ i, ∀ v ∈ box N, nd (p i) v = r i → ∀ t, v ∉ burning N s (repair N s plan) t := by
    intro i v hv hvr
    obtain ⟨t, h4, h5, h6⟩ := h3 ⟨i, v⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨hv, hvr⟩⟩)
    refine hleg.not_burning (mem_defended_repair (t := t) ?_ hv fun hb => ?_)
    · rw [hplan]
      dsimp only
      rw [ite_eq_right (by omega)]
      exact Finset.mem_image.2 ⟨_, h6, rfl⟩
    · have h7 := nd_le_of_mem_burning hb
      have h8 := nd_triangle s v (p i)
      rw [nd_comm v, hvr] at h8
      have h9 := hfar i
      dsimp only at h4
      omega
  refine ⟨repair N s plan, hleg, repair_eq_of_legal h0 fun t ht => ?_, fun i v hv => ?_,
    fun t v hv => ?_⟩
  · rw [hplan]; exact ite_eq_left ht
  · rw [Finset.mem_filter] at hv
    refine mem_saved.2 ⟨hv.1, fun t => ?_⟩
    have key : ∀ t, ∀ v ∈ box N, nd (p i) v ≤ r i → v ∉ burning N s (repair N s plan) t := by
      intro t
      induction t with
      | zero =>
        intro v _ hv hb
        rw [burning, Finset.mem_singleton] at hb
        subst hb
        have := hfar i
        rw [nd_comm] at this
        omega
      | succ t ih =>
        intro v hvN hv hb
        rcases mem_burning_succ.1 hb with hb' | ⟨_, _, w, hw, hwv⟩
        · exact ih v hvN hv hb'
        · have h4 : ¬ nd (p i) w ≤ r i := fun h => ih w (burning_subset hs t hw) h hw
          have h5 := nd_triangle (p i) v w
          rw [hwv.symm.nd_eq] at h5
          exact hsph i v hvN (by omega) _ hb
    exact key t v hv.1 hv.2
  · obtain ⟨t', _, h5⟩ := mem_defended.1 hv
    have h6 := repair_subset plan t' h5
    rw [hplan] at h6
    dsimp only at h6
    rw [Finset.mem_union]
    split_ifs at h6 with h7
    · exact Or.inl (Finset.mem_biUnion.2 ⟨t', Finset.mem_range.2 h7, h6⟩)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h6
      have h8 := Finset.mem_sigma.1 (h2 t' hx)
      exact Or.inr (Finset.mem_biUnion.2 ⟨x.1, Finset.mem_univ _, h8.2⟩)

/-! ### Asymptotics -/

/-- Needed to choose the radii `h_i` in Section 7. -/
theorem NiceDensity.layerInverse_spec {α : Fin d → ℝ≥0∞} (hD : NiceDensity α) {b : ℝ}
    (hb : 0 ≤ b) : 0 ≤ layerInverse α b ∧ layerDensity α (layerInverse α b) = b := by
  have hex : ∃ r ∈ Set.Ici (0 : ℝ), layerDensity α r = b := by
    obtain ⟨R, hR0, hR⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hD.unbounded.eventually_ge_atTop b)).exists
    have h1 : ContinuousOn (layerDensity α) (Set.Icc 0 R) :=
      hD.cont.mono fun x hx => hx.1
    obtain ⟨r, hr, hrb⟩ := intermediate_value_Icc hR0 h1
      ⟨by rw [hD.zero]; exact hb, hR⟩
    exact ⟨r, hr.1, hrb⟩
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

section
variable {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ} {g : ℕ → ℕ → ℕ}
  {M : ℕ → ℝ} {F : ℝ → ℝ}

/-- The remark on allowances through time `o(n)` from the start of the written proof. -/
theorem BudgetLimit.prefix_small (hB : BudgetLimit N g M F) {u : ℕ → ℕ}
    (hu : (fun n => (u n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∑ t ∈ Finset.range (u n), (g n t : ℝ)) ≤ ε * M n := by
  have h1 : ∀ᶠ x in 𝓝[Set.Ici 0] (0 : ℝ), F x < ε :=
    (hB.limit_continuous 0 (Set.mem_Ici.2 le_rfl)).eventually_lt_const (by
      rw [hB.limit_zero]; exact hε)
  obtain ⟨δ, hδ, hδF⟩ : ∃ δ : ℝ, 0 < δ ∧ F δ < ε := by
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), F x < ε :=
      h1.filter_mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    obtain ⟨δ, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨δ, h4, h3⟩
  filter_upwards [hu.bound hδ, (hB.supply_tendsto δ hδ.le).eventually_lt_const hδF,
    eventually_ge_atTop 1] with n h2 h3 h4
  have hM := hB.scale_pos n h4
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h2
  rw [div_lt_iff₀ hM] at h3
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_)
    fun _ _ _ => by positivity) h3.le
  exact (Nat.le_floor h2).trans (Nat.le_succ _)

/-- The construction of Section 7 for a finite list, along a filter. -/
theorem realize_finite {L : Filter ℕ} [L.NeBot] (hL : L ≤ atTop) (hQ : ScaledBoxes N s a z)
    (hB : BudgetLimit N g M F) {α : Fin d → ℝ≥0∞} (hr : RatiosAlong L N M α)
    (hD : NiceDensity α) {i0 : Fin d} (hi0 : 0 < a i0) (hC : CountLimits L N M α i0)
    {σ₀ : ℕ → Strategy d} (hσ₀ : LegalSequence N s g σ₀) {u : ℕ → ℕ}
    (hu : (fun n => (u n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ))
    {m : ℕ} (x : Fin m → Fin d → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 a)
    (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (hF : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => l1Dist (x j) z ≤ l1Dist (x i) z), b j <
      F (l1Dist (x i) z)) :
    ∃ σ : ℕ → Strategy d, LegalSequence N s g σ ∧
      (∀ n, 1 ≤ n → ∀ t < u n, σ n t = σ₀ n t) ∧
      ∃ (p : ℕ → Fin m → Vertex d) (r : ℕ → Fin m → ℕ),
        (∀ i j, Tendsto (fun n => (p n i j : ℝ) / n) L (𝓝 (x i j))) ∧
        (∀ i, Tendsto (fun n => (r n i : ℝ) / n) L (𝓝 0)) ∧
        (∀ᶠ n in L,
          (∀ i, ((box (N n)).filter fun v => nd (p n i) v ≤ r n i) ⊆
            saved (N n) (s n) (σ n)) ∧
          ∀ t, defended (σ n) t ⊆ (Finset.range (u n)).biUnion (σ₀ n) ∪
            Finset.univ.biUnion fun i => (box (N n)).filter fun v => nd (p n i) v = r n i) ∧
        ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L,
          (((box (N n)).filter fun v => nd (p n i) v = r n i).card : ℝ) ≤ (b i + ε) * M n ∧
          (savedMass α (interiorCount a (x i)) (b i) - ε) * (firstScale (N n) (M n) * M n) ≤
            (((box (N n)).filter fun v => nd (p n i) v ≤ r n i).card : ℝ) := by
  have _ := hr
  have hM := hB.scale_tendsto
  have hsm := hB.scale_small
  set T : ℕ → ℝ := fun n => firstScale (N n) (M n) with hT
  have hn1 : ∀ᶠ n in L, 1 ≤ n := hL (eventually_ge_atTop 1)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) L atTop := tendsto_natCast_atTop_atTop.mono_left hL
  have hTtop : Tendsto T L atTop := (scale_tendsto hQ hM hsm).mono_left hL
  have hTn : Tendsto (fun n => T n / n) L (𝓝 0) := (scale_isLittleO hQ hM hsm).mono_left hL
  have hTpos : ∀ᶠ n in L, 0 < T n := hTtop.eventually_gt_atTop 0
  have hMpos : ∀ᶠ n in L, 0 < M n := (hM.mono_left hL).eventually_gt_atTop 0
  -- interior coordinates, radii and centres
  set J : Fin m → Finset (Fin d) := fun i => Finset.univ.filter fun j => 0 < x i j ∧ x i j < a j
    with hJ
  set c : Fin m → ℝ := fun i => layerInverse α (b i / 2 ^ (J i).card) with hc
  have hcs : ∀ i, 0 ≤ c i ∧ layerDensity α (c i) = b i / 2 ^ (J i).card := fun i =>
    hD.layerInverse_spec (div_nonneg (hb i).le (by positivity))
  have hc0 : ∀ i, 0 < c i := fun i => by
    refine (hcs i).1.lt_of_ne fun h => ?_
    have h1 := (hcs i).2
    rw [← h, hD.zero] at h1
    have : 0 < b i / 2 ^ (J i).card := div_pos (hb i) (by positivity)
    linarith
  set r : ℕ → Fin m → ℕ := fun n i => ⌊c i * T n⌋₊ with hrdef
  set p : ℕ → Fin m → Vertex d := fun n i j =>
    if j ∈ J i then ⌊x i j * n⌋₊ else if x i j = 0 then 0 else N n j - 1 with hp
  have hside : ∀ j, Tendsto (fun n => (N n j : ℝ) / n) L (𝓝 (a j)) := fun j =>
    (hQ.side_tendsto j).mono_left hL
  have hend : ∀ i j, j ∉ J i → x i j = 0 ∨ (x i j ≠ 0 ∧ x i j = a j) := by
    intro i j hj
    by_cases h0 : x i j = 0
    · exact Or.inl h0
    · refine Or.inr ⟨h0, le_antisymm ((hx i).2 j) ?_⟩
      by_contra hlt
      push Not at hlt
      exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        lt_of_le_of_ne ((hx i).1 j) (Ne.symm h0), hlt⟩)
  have hpt : ∀ i j, Tendsto (fun n => (p n i j : ℝ) / n) L (𝓝 (x i j)) := by
    intro i j
    by_cases hj : j ∈ J i
    · refine ((tendsto_nat_floor_mul_div_atTop ((hx i).1 j)).comp hcast).congr fun n => ?_
      simp only [hp, hj, ite_true, Function.comp]
    · rcases hend i j hj with h0 | ⟨h0, h1⟩
      · simp [hp, hj, h0]
      · rw [h1]
        have h2 : Tendsto (fun n : ℕ => (N n j : ℝ) / n - 1 / n) L (𝓝 (a j)) := by
          simpa using (hside j).sub (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hcast)
        refine h2.congr' ?_
        filter_upwards [hn1] with n hn
        simp only [hp, hj, h0, ite_false]
        rw [Nat.cast_sub (hQ.side_pos n hn j)]
        push_cast
        ring
  have hrT : ∀ i, Tendsto (fun n => (r n i : ℝ) / T n) L (𝓝 (c i)) := fun i =>
    (tendsto_nat_floor_mul_div_atTop (hcs i).1).comp hTtop
  have hrn : ∀ i, Tendsto (fun n => (r n i : ℝ) / n) L (𝓝 0) := by
    intro i
    have := (hrT i).mul hTn
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hTpos] with n hn
    field_simp
  have hrtop : ∀ i, Tendsto (fun n => (r n i : ℝ)) L atTop := by
    intro i
    have := (hrT i).pos_mul_atTop (hc0 i) hTtop
    refine this.congr' ?_
    filter_upwards [hTpos] with n hn
    field_simp
  -- comparison of quantities of order `n`
  have hcomp : ∀ {f g : ℕ → ℝ} {l l' : ℝ}, Tendsto (fun n => f n / n) L (𝓝 l) →
      Tendsto (fun n => g n / n) L (𝓝 l') → l < l' → ∀ᶠ n in L, f n < g n := by
    intro f g l l' h1 h2 h3
    filter_upwards [h1.eventually_lt h2 h3, hn1] with n h4 h5
    exact (div_lt_div_iff_of_pos_right (by exact_mod_cast h5)).1 h4
  have hgeo : ∀ i, ∀ᶠ n in L, p n i ∈ box (N n) ∧
      (∀ j ∈ J i, r n i ≤ p n i j ∧ p n i j + r n i < N n j) ∧
      (∀ j ∉ J i, p n i j = 0 ∨ p n i j + 1 = N n j) ∧ r n i < N n i0 ∧ (J i).card ≤ r n i := by
    intro i
    have h1 : ∀ᶠ n in L, ∀ j ∈ J i, r n i ≤ p n i j ∧ p n i j + r n i < N n j := by
      rw [eventually_all]
      intro j
      by_cases hj : j ∈ J i
      · have hj' := (Finset.mem_filter.1 hj).2
        have h2 := hcomp (hrn i) (hpt i j) hj'.1
        have h3 : Tendsto (fun n => ((p n i j : ℝ) + r n i) / n) L (𝓝 (x i j)) := by
          simpa [add_div] using (hpt i j).add (hrn i)
        filter_upwards [h2, hcomp h3 (hside j) hj'.2] with n h4 h5 _
        exact ⟨by exact_mod_cast h4.le, by exact_mod_cast h5⟩
      · exact Eventually.of_forall fun n h => absurd h hj
    filter_upwards [h1, hn1, hcomp (hrn i) (hside i0) hi0,
      (hrtop i).eventually_ge_atTop ((J i).card : ℝ)] with n h2 h3 h4 h5
    have h6 : ∀ j ∉ J i, p n i j = 0 ∨ p n i j + 1 = N n j := by
      intro j hj
      have := hQ.side_pos n h3 j
      simp only [hp, hj, ite_false]
      split_ifs
      · exact Or.inl rfl
      · right; omega
    refine ⟨mem_box.2 fun j => ?_, h2, h6, by exact_mod_cast h4, by exact_mod_cast h5⟩
    by_cases hj : j ∈ J i
    · have := (h2 j hj).2; omega
    · have := hQ.side_pos n h3 j
      rcases h6 j hj with h7 | h7 <;> omega
  -- the sizes of the spheres and balls
  have hsize : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L,
      (((box (N n)).filter fun v => nd (p n i) v = r n i).card : ℝ) ≤ (b i + ε) * M n ∧
      (savedMass α (interiorCount a (x i)) (b i) - ε) * (T n * M n) ≤
        (((box (N n)).filter fun v => nd (p n i) v ≤ r n i).card : ℝ) := by
    intro i ε hε
    have h1 := (hC.lay_tendsto (fun n => r n i) (c i) (hcs i).1 (hrT i)).const_mul
      ((2 : ℝ) ^ (J i).card)
    rw [(hcs i).2, mul_div_cancel₀ _ (by positivity)] at h1
    have h2 : Tendsto (fun n => ((r n i - (J i).card : ℕ) : ℝ) / T n) L (𝓝 (c i)) := by
      have h3 : Tendsto (fun n => (r n i : ℝ) / T n - (J i).card / T n) L (𝓝 (c i)) := by
        simpa using (hrT i).sub (tendsto_const_nhds.div_atTop hTtop)
      refine h3.congr' ?_
      filter_upwards [(hrtop i).eventually_ge_atTop ((J i).card : ℝ)] with n hn
      rw [Nat.cast_sub (by exact_mod_cast hn), sub_div]
    have h4 := (hC.ray_tendsto (fun n => r n i - (J i).card) (c i) (hcs i).1 h2).const_mul
      ((2 : ℝ) ^ (J i).card)
    have h5 : savedMass α (interiorCount a (x i)) (b i) = 2 ^ (J i).card * profileVolume α (c i) :=
      rfl
    rw [h5]
    filter_upwards [hgeo i, h1.eventually_lt_const (show b i < b i + ε by linarith),
      h4.eventually_const_lt (show 2 ^ (J i).card * profileVolume α (c i) - ε < _ by linarith),
      hTpos, hMpos] with n h6 h7 h8 h9 h10
    obtain ⟨g1, g2, g3, g4, g5⟩ := h6
    have e1 : (((box (N n)).filter fun v => nd (p n i) v = r n i).card : ℝ) ≤
        2 ^ (J i).card * lay (N n) i0 (r n i) := by
      exact_mod_cast card_sphere_le g1 (J i) g3 g4
    have e2 : (2 ^ (J i).card * ray (N n) i0 (r n i - (J i).card) : ℝ) ≤
        ((box (N n)).filter fun v => nd (p n i) v ≤ r n i).card := by
      exact_mod_cast le_card_ball g1 (J i) g2 g3 g4 g5
    rw [← mul_div_assoc, div_lt_iff₀ h10] at h7
    rw [← mul_div_assoc, lt_div_iff₀ (mul_pos h9 h10)] at h8
    exact ⟨e1.trans h7.le, h8.le.trans e2⟩
  -- deadlines strictly before the distances
  have hdl : ∀ i, ∃ e : ℝ, 0 < e ∧ e < l1Dist (x i) z ∧
      ∑ j ∈ Finset.univ.filter (fun j => l1Dist (x j) z ≤ l1Dist (x i) z), b j <
        F (l1Dist (x i) z - e) := by
    intro i
    have h0 : 0 ≤ l1Dist (x i) z := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : 0 < ∑ j ∈ Finset.univ.filter (fun j => l1Dist (x j) z ≤ l1Dist (x i) z), b j :=
      Finset.sum_pos (fun j _ => hb j) ⟨i, by simp⟩
    have h2 : 0 < l1Dist (x i) z := by
      refine h0.lt_of_ne fun h => ?_
      have := hF i
      rw [← h, hB.limit_zero, h] at this
      linarith
    have h3 : ContinuousAt F (l1Dist (x i) z) :=
      hB.limit_continuous.continuousAt (Ici_mem_nhds h2)
    have h4 : Tendsto (fun e : ℝ => F (l1Dist (x i) z - e)) (𝓝[>] 0) (𝓝 (F (l1Dist (x i) z))) := by
      refine Tendsto.comp (y := 𝓝 (l1Dist (x i) z)) h3 ?_
      have : Tendsto (fun e : ℝ => l1Dist (x i) z - e) (𝓝 0) (𝓝 (l1Dist (x i) z - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨e, h5, h6, h7⟩ := ((h4.eventually_const_lt (hF i)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h2)).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)))).exists
    exact ⟨e, h7, h6, h5⟩
  choose e he0 he1 he2 using hdl
  set dl : ℕ → Fin m → ℕ := fun n i => ⌊(l1Dist (x i) z - e i) * n⌋₊ with hdldef
  have hgood : ∀ᶠ n in L, ∀ i,
      (∑ j ∈ Finset.univ.filter (fun j => l1Dist (x j) z ≤ l1Dist (x i) z),
        ((box (N n)).filter fun v => nd (p n j) v = r n j).card +
          ∑ t ∈ Finset.range (u n), g n t ≤ ∑ t ∈ Finset.range (dl n i + 1), g n t) ∧
      dl n i + r n i < nd (s n) (p n i) := by
    rw [eventually_all]
    intro i
    set A := Finset.univ.filter (fun j => l1Dist (x j) z ≤ l1Dist (x i) z) with hA
    set δ := (F (l1Dist (x i) z - e i) - ∑ j ∈ A, b j) / (m + 3) with hδ
    have hδ0 : 0 < δ := div_pos (by linarith [he2 i]) (by positivity)
    have hδe : (m + 3) * δ = F (l1Dist (x i) z - e i) - ∑ j ∈ A, b j := by
      rw [hδ]; field_simp
    have h1 : ∀ᶠ n in L, ∀ j,
        (((box (N n)).filter fun v => nd (p n j) v = r n j).card : ℝ) ≤ (b j + δ) * M n :=
      eventually_all.2 fun j => (hsize j δ hδ0).mono fun n h => h.1
    have hdist : Tendsto (fun n => (nd (s n) (p n i) : ℝ) / n) L (𝓝 (l1Dist (x i) z)) := by
      have h2 : Tendsto (fun n : ℕ => ∑ j, |(p n i j : ℝ) / n - (s n j : ℝ) / n|) L
          (𝓝 (l1Dist (x i) z)) :=
        tendsto_finsetSum _ fun j _ =>
          ((hpt i j).sub ((hQ.ignition_tendsto j).mono_left hL)).abs
      refine h2.congr' ?_
      filter_upwards [hn1] with n hn
      have h3 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [nd_comm, nd_cast, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_div, abs_div, abs_of_pos h3]
    have hdn : Tendsto (fun n => ((dl n i : ℝ) + r n i) / n) L (𝓝 (l1Dist (x i) z - e i)) := by
      have h2 := ((tendsto_nat_floor_mul_div_atTop (sub_nonneg.2 (he1 i).le)).comp hcast).add
        (hrn i)
      rw [add_zero] at h2
      refine h2.congr fun n => ?_
      rw [add_div]
      rfl
    have h4 := hL ((hB.supply_tendsto _ (sub_nonneg.2 (he1 i).le)).eventually_const_lt
      (show F (l1Dist (x i) z - e i) - δ < _ by linarith))
    filter_upwards [h1, h4, hL (hB.prefix_small hu hδ0), hMpos,
      hcomp hdn hdist (by linarith [he0 i])] with n h5 h6 h7 h8 h9
    refine ⟨?_, by exact_mod_cast h9⟩
    rw [lt_div_iff₀ h8] at h6
    have h10 : (∑ j ∈ A, (((box (N n)).filter fun v => nd (p n j) v = r n j).card : ℝ)) ≤
        (∑ j ∈ A, b j + m * δ) * M n := by
      calc _ ≤ ∑ j ∈ A, (b j + δ) * M n := Finset.sum_le_sum fun j _ => h5 j
        _ = (∑ j ∈ A, b j + A.card * δ) * M n := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          have : (A.card : ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ A).trans (by simp)
          gcongr
    have h11 : (∑ j ∈ A, (((box (N n)).filter fun v => nd (p n j) v = r n j).card : ℝ)) +
        ∑ t ∈ Finset.range (u n), (g n t : ℝ) ≤ ∑ t ∈ Finset.range (dl n i + 1), (g n t : ℝ) := by
      have h12 : (∑ j ∈ A, b j + m * δ) * M n + δ * M n ≤
          (F (l1Dist (x i) z - e i) - δ) * M n := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ h8.le
        linarith
      linarith
    exact_mod_cast h11
  -- choose the strategies
  have hall : ∀ n, ∃ τ : Strategy d, (1 ≤ n → IsLegal (N n) (s n) (g n) τ ∧
      ∀ t < u n, τ t = σ₀ n t) ∧ (1 ≤ n → (∀ i,
      (∑ j ∈ Finset.univ.filter (fun j => l1Dist (x j) z ≤ l1Dist (x i) z),
        ((box (N n)).filter fun v => nd (p n j) v = r n j).card +
          ∑ t ∈ Finset.range (u n), g n t ≤ ∑ t ∈ Finset.range (dl n i + 1), g n t) ∧
      dl n i + r n i < nd (s n) (p n i)) →
      (∀ i, ((box (N n)).filter fun v => nd (p n i) v ≤ r n i) ⊆ saved (N n) (s n) τ) ∧
      ∀ t, defended τ t ⊆ (Finset.range (u n)).biUnion (σ₀ n) ∪
        Finset.univ.biUnion fun i => (box (N n)).filter fun v => nd (p n i) v = r n i) := by
    intro n
    by_cases hn : 1 ≤ n
    · by_cases hg : ∀ i, (∑ j ∈ Finset.univ.filter (fun j => l1Dist (x j) z ≤ l1Dist (x i) z),
          ((box (N n)).filter fun v => nd (p n j) v = r n j).card +
            ∑ t ∈ Finset.range (u n), g n t ≤ ∑ t ∈ Finset.range (dl n i + 1), g n t) ∧
          dl n i + r n i < nd (s n) (p n i)
      · obtain ⟨τ, h1, h2, h3, h4⟩ := realize_one (hQ.ignition_mem n hn) (hσ₀ n hn) (u n) (p n)
          (r n) (dl n) (fun i => l1Dist (x i) z) (fun i => (hg i).1) (fun i => (hg i).2)
        exact ⟨τ, fun _ => ⟨h1, h2⟩, fun _ _ => ⟨h3, h4⟩⟩
      · exact ⟨σ₀ n, fun _ => ⟨hσ₀ n hn, fun _ _ => rfl⟩, fun _ h => absurd h hg⟩
    · exact ⟨σ₀ n, fun h => absurd h hn, fun h => absurd h hn⟩
  choose σ hσ1 hσ2 using hall
  refine ⟨σ, fun n hn => (hσ1 n hn).1, fun n hn => (hσ1 n hn).2, p, r, hpt, hrn, ?_, hsize⟩
  filter_upwards [hgood, hn1] with n h1 h2
  exact hσ2 n h2 h1

end

end SharpClassificationSavingProfilesUnrestricted
