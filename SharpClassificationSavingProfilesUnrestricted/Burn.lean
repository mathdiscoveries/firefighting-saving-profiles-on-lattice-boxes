/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Setting

/-!
# Almost all vertices burn near their distance time

Estimate (5) of the written proof. Assume `Setting L N s a z g M F α` with a nontrivial filter `L`,
take a legal escaping sequence and fix `0 < η ≤ 1`. Then for some fixed `ε > 0`, eventually along
`L`, all but `O(T M)` vertices of the patch of radius `⌊ε n⌋` around the ignition burn by turn
`⌊η n⌋`.
Every other vertex of the box is the end of a displacement that starts in this patch and leads away
from the ignition, and displacements are taken from a list of bounded length.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

/-- Lower ends of the patch of radius `r` around `s`. -/
def patchLo (s : Vertex d) (r : ℕ) : Fin d → ℕ := fun i => s i - r

/-- Upper ends of the patch of radius `r` around `s`. -/
def patchHi (N : Fin d → ℕ) (s : Vertex d) (r : ℕ) : Fin d → ℕ := fun i => min (N i) (s i + r + 1)

/-- The displacements whose coordinates are multiples `k r` with `|k| ≤ K`. -/
def steps (d K r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => (Finset.Icc (-(K : ℤ)) K).image fun k => k * r

theorem card_steps (d K r : ℕ) : (steps d K r).card ≤ (2 * K + 1) ^ d := by
  rw [steps, Fintype.card_piFinset]
  calc _ ≤ ∏ _i : Fin d, (2 * K + 1) := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        fun i _ => Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
    _ = _ := by simp

/-- Used in place of the cover by translates in the proof of (5). -/
theorem translate_count {N : Fin d → ℕ} {s : Vertex d} {σ : Strategy d}
    (hs : s ∈ box N) {r K : ℕ} (hr : 0 < r) (hK : ∀ i, N i ≤ K * r) (t1 Λ : ℕ)
    (hΛ : ∀ v ∈ box N, nd s v ≤ Λ) :
    ((box N).filter fun v => v ∉ burning N s σ (nd s v + t1)).card ≤
      (2 * K + 1) ^ d * ((reg (patchLo s r) (patchHi N s r) \ burning N s σ t1).card +
        Λ * (defended σ (t1 + Λ)).card) := by
  set U := reg (patchLo s r) (patchHi N s r) with hU
  have hreg : reg (fun _ => 0) N = box N := by ext v; simp [mem_reg, mem_box]
  set Δ := (steps d K r).filter fun w => ∑ i, (w i).natAbs ≤ Λ with hΔ
  let Sw : (Fin d → ℤ) → Finset (Vertex d) := fun w =>
    (box N).filter fun v => v ∉ burning N s σ (t1 + ∑ i, (w i).natAbs) ∧
      ∃ p ∈ U, ∀ i, (v i : ℤ) = p i + w i
  have hUbox : U ⊆ box N := fun p hp => mem_box.2 fun i => by
    have := (mem_reg.1 hp i).2; simp only [patchHi] at this; omega
  have hSw : ∀ w ∈ Δ, (Sw w).card ≤ (U \ burning N s σ t1).card +
      Λ * (defended σ (t1 + Λ)).card := by
    intro w hw
    have hwΛ := (Finset.mem_filter.1 hw).2
    have h1 := card_blocked_le (lo := fun _ => 0) (hi := N) _ w rfl
      (fun j => burning N s σ (t1 + j)) (defended σ (t1 + Λ))
      (fun j hj v hv w' hw' hadj hnb => by
        by_contra hD
        rw [hreg] at hw'
        exact hnb (burning_step hv hadj hw' fun h =>
          hD (defended_mono (Nat.add_le_add_left (hj.le.trans hwΛ) t1) h)))
      (fun j _ => by rw [hreg]; exact burning_subset hs _)
    refine le_trans ?_ (add_le_add le_rfl (h1.trans (Nat.mul_le_mul_right _ hwΛ)))
    refine le_trans ?_ (Finset.card_union_le _ _)
    refine Finset.card_le_card_of_forall_subsingleton
      (fun v p => ∀ i, (v i : ℤ) = p i + w i) ?_ ?_
    · intro v hv
      obtain ⟨hvb, hvB, p, hp, hpv⟩ := Finset.mem_filter.1 hv
      refine ⟨p, ?_, hpv⟩
      by_cases hpB : p ∈ burning N s σ t1
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨by simpa using hpB, v, ?_, hvB, hpv⟩)
        rw [hreg]; exact hvb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hp, hpB⟩)
    · intro p _ v hv v' hv'
      funext i
      have h1 := hv.2 i
      have h2 := hv'.2 i
      omega
  have hcover : ((box N).filter fun v => v ∉ burning N s σ (nd s v + t1)) ⊆ Δ.biUnion Sw := by
    intro v hv
    obtain ⟨hvb, hvB⟩ := Finset.mem_filter.1 hv
    have hsN := mem_box.1 hs
    have hvN := mem_box.1 hvb
    set k : Fin d → ℤ := fun i =>
      ((v i : ℤ) - s i).sign * ((((v i - s i) + (s i - v i)) / r : ℕ) : ℤ)
      with hk
    set w : Fin d → ℤ := fun i => k i * r with hw
    have hdiv : ∀ i, ∃ m e : ℕ, (v i - s i) + (s i - v i) = m * r + e ∧ e < r ∧ m ≤ K ∧
        ((s i ≤ v i ∧ w i = m * r ∧ k i = m) ∨ (v i ≤ s i ∧ w i = -(m * r) ∧ k i = -m)) := by
      intro i
      refine ⟨((v i - s i) + (s i - v i)) / r, ((v i - s i) + (s i - v i)) % r, ?_,
        Nat.mod_lt _ hr, ?_, ?_⟩
      · rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
      · refine Nat.div_le_of_le_mul ?_
        have := hsN i; have := hvN i; have := hK i
        rw [mul_comm]; omega
      · rcases lt_trichotomy (s i) (v i) with h | h | h
        · left
          have : ((v i : ℤ) - s i).sign = 1 := Int.sign_eq_one_of_pos (by omega)
          refine ⟨h.le, ?_, ?_⟩ <;> simp only [hw, hk, this, one_mul]
        · left
          simp [hw, hk, h]
        · right
          have : ((v i : ℤ) - s i).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
          refine ⟨h.le, ?_, ?_⟩ <;> simp only [hw, hk, this, neg_mul, one_mul]
    have hnat : ∀ i, (w i).natAbs ≤ (s i - v i) + (v i - s i) := by
      intro i
      obtain ⟨m, e, h1, h2, _, h3⟩ := hdiv i
      have : (((m * r : ℕ) : ℤ)) = m * r := by push_cast; ring
      rcases h3 with ⟨_, h3, _⟩ | ⟨_, h3, _⟩ <;> rw [h3, ← this] <;> omega
    have hnd : ∑ i, (w i).natAbs ≤ nd s v := Finset.sum_le_sum fun i _ => hnat i
    rw [Finset.mem_biUnion]
    refine ⟨w, Finset.mem_filter.2 ⟨?_, hnd.trans (hΛ v hvb)⟩, Finset.mem_filter.2 ⟨hvb, ?_, ?_⟩⟩
    · rw [steps, Fintype.mem_piFinset]
      intro i
      refine Finset.mem_image.2 ⟨k i, Finset.mem_Icc.2 ?_, rfl⟩
      obtain ⟨m, e, _, _, h0, h3⟩ := hdiv i
      rcases h3 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> rw [h3] <;> omega
    · exact fun h => hvB (burning_mono (by omega) h)
    · refine ⟨fun i => ((v i : ℤ) - w i).toNat, mem_reg.2 fun i => ?_, fun i => ?_⟩
      · obtain ⟨m, e, h1, h2, _, h3⟩ := hdiv i
        have h4 : (((m * r : ℕ) : ℤ)) = m * r := by push_cast; ring
        have := hsN i; have := hvN i
        simp only [patchLo, patchHi]
        rcases h3 with ⟨h5, h3, _⟩ | ⟨h5, h3, _⟩ <;> rw [h3, ← h4] <;> omega
      · obtain ⟨m, e, h1, h2, _, h3⟩ := hdiv i
        have h4 : (((m * r : ℕ) : ℤ)) = m * r := by push_cast; ring
        change (v i : ℤ) = ((((v i : ℤ) - w i).toNat : ℕ) : ℤ) + w i
        rcases h3 with ⟨h5, h3, _⟩ | ⟨h5, h3, _⟩ <;> rw [h3, ← h4] <;> omega
  calc _ ≤ (Δ.biUnion Sw).card := Finset.card_le_card hcover
    _ ≤ Δ.card * _ := Finset.card_biUnion_le_card_mul _ _ _ hSw
    _ ≤ _ := Nat.mul_le_mul_right _
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans (card_steps d K r))

/-- Fixes the number of stages in the time estimates of `patch_time` and `crude_phase`. -/
theorem exists_doubling {h0 m : ℕ} (h1 : 0 < h0) (h2 : h0 ≤ m) :
    ∃ J : ℕ, m ≤ 2 ^ J * h0 ∧ 2 ^ J * h0 ≤ 2 * m ∧ ∀ j < J, 2 ^ j * h0 < m := by
  have hex : ∃ J : ℕ, m ≤ 2 ^ J * h0 :=
    ⟨m, (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ h1)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_, fun j hj => not_le.1 (Nat.find_min hex hj)⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; omega
  · have := Nat.find_min hex (Nat.sub_lt h one_pos)
    have h3 : 2 ^ (Nat.find hex) = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h3, mul_assoc]
    omega

namespace Setting

variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞}

theorem dim_pos (E : Setting L N s a z g M F α) : 0 < d :=
  Fin.pos E.boxes.macroscopic.choose

/-- The time `t₁` in the proof of (5). -/
theorem patch_time [L.NeBot] (E : Setting L N s a z g M F α) {σ : ℕ → Strategy d}
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ ε K : ℝ, 0 < ε ∧ 1 ≤ K ∧ ∀ᶠ n : ℕ in L,
      ((reg (patchLo (s n) ⌊ε * n⌋₊) (patchHi (N n) (s n) ⌊ε * n⌋₊) \
        burning (N n) (s n) (σ n) ⌊η * n⌋₊).card : ℝ) ≤
          K * (firstScale (N n) (M n) * M n) := by
  obtain ⟨i0, hi0⟩ := E.boxes.macroscopic
  obtain ⟨u, hu, hub⟩ := hesc
  set c1 : ℝ := ((cutConst d : ℕ) : ℝ) with hc1
  have hc1pos : 0 < c1 := by
    have : 0 < cutConst d := by unfold cutConst; have := E.dim_pos; positivity
    rw [hc1]; exact Nat.cast_pos.2 this
  set C2 : ℝ := 2 ^ (d + 2) * c1 with hC2
  have hC2pos : 0 < C2 := by positivity
  have hF1 : 0 ≤ F 1 := E.F_nonneg zero_le_one
  set K : ℝ := 1 + 16 * c1 * (F 1 + 1) with hKdef
  have hK : 1 ≤ K := by
    have : 0 ≤ 16 * c1 * (F 1 + 1) := by positivity
    linarith
  set ε : ℝ := min (η / (32 * C2 + 2)) (a i0 / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεη : (32 * C2 + 2) * ε ≤ η := by
    calc _ ≤ (32 * C2 + 2) * (η / (32 * C2 + 2)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = η := by field_simp
  have hεa : ε < a i0 := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨ε, (2 * K + 1) ^ d, hε0, one_le_pow₀ (by linarith), ?_⟩
  have hu' : ∀ᶠ n : ℕ in L, (u n : ℝ) ≤ ε / 2 * n := by
    filter_upwards [((isLittleO_iff.1 hu) (half_pos hε0)).filter_mono E.le] with n h
    simpa [Real.norm_of_nonneg] using h
  filter_upwards [E.volume_lower hi0 hK, E.volume_upper (by linarith : (1 : ℝ) ≤ 2 * K + 1),
    E.scale, E.M_pos, E.defended_le hσ zero_le_one one_pos, E.ge 1, E.ge (4 / ε), E.side_ge hεa,
    (hub.mono_left E.le).eventually_ge_atTop ((2 * K + 1) ^ d), hu', E.ignition,
    E.scale_le (show 0 < ε / (4 * K) by positivity)]
    with n hVl hVu hT hM hD hn1 hnε hNi hub' hun hsn hTs
  set T := firstScale (N n) (M n) with hTdef
  have hT0 : 0 < T := by linarith [hT.1]
  have hP : 0 < T * M n := by positivity
  set r := ⌊ε * n⌋₊ with hr
  have hεn : 4 ≤ ε * n := by rwa [div_le_iff₀' hε0] at hnε
  have hr1 : (r : ℝ) ≤ ε * n := Nat.floor_le (by positivity)
  have hr2 : ε * n < r + 1 := Nat.lt_floor_add_one _
  set h0 := ⌈2 * K * T⌉₊ with hh0
  have hh1 : 2 * K * T ≤ h0 := Nat.le_ceil _
  have hh2 : (h0 : ℝ) < 2 * K * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh0pos : 0 < h0 := Nat.ceil_pos.2 (by positivity)
  have hKT : 2 * K * T ≤ ε * n / 2 := by
    calc 2 * K * T ≤ 2 * K * (ε / (4 * K) * n) := by gcongr
      _ = _ := by field_simp; ring
  have hh0r : h0 ≤ 2 * r + 1 := by
    have : (h0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := exists_doubling hh0pos hh0r
  have hsN := mem_box.1 hsn
  set lo := patchLo (s n) r with hlo
  set hi := patchHi (N n) (s n) r with hhi
  have hlohi : ∀ i, lo i < hi i := fun i => by
    have := hsN i; simp only [hlo, hhi, patchLo, patchHi]; omega
  have hside1 : ∀ i, hi i - lo i ≤ 2 ^ J * h0 := fun i => le_trans (by
    simp only [hlo, hhi, patchLo, patchHi]; omega) hJ1
  have hside2 : ∀ i, min (N n i) (r + 1) ≤ hi i - lo i := fun i => by
    have := hsN i; simp only [hlo, hhi, patchLo, patchHi]; omega
  have hUbox : reg lo hi ⊆ box (N n) := fun p hp => mem_box.2 fun i => by
    have := (mem_reg.1 hp i).2; simp only [hhi, patchHi] at this; omega
  have hV0 : (cutVol lo hi h0 : ℝ) ≤ (2 * K + 1) ^ d * (T * M n) := by
    refine (cutVol_le_boxVolume (N := N n) (fun i => min_le_left _ _) h0).trans ?_
    refine hVu h0 (by positivity) ?_
    nlinarith [hT.1]
  have hS : u n + 2 * (2 ^ (d + 2) * cutConst d * (2 ^ J * h0)) ≤ ⌊η * n⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : ((2 ^ J * h0 : ℕ) : ℝ) ≤ 2 * (2 * r + 1) := by exact_mod_cast hJ2
    have h2 : ((2 ^ J * h0 : ℕ) : ℝ) ≤ 6 * (ε * n) := by linarith
    push_cast at h2 ⊢
    calc (u n : ℝ) + 2 * (2 ^ (d + 2) * cutConst d * (2 ^ J * h0))
        = u n + 2 * C2 * (2 ^ J * h0) := by rw [hC2, hc1]; ring
      _ ≤ ε / 2 * n + 2 * C2 * (6 * (ε * n)) := by gcongr
      _ ≤ (32 * C2 + 2) * ε * n := by
          nlinarith [mul_pos hC2pos (mul_pos hε0 (by linarith : (0:ℝ) < n))]
      _ ≤ η * n := by gcongr
  have hηn : ⌊η * n⌋₊ ≤ ⌊(1 : ℝ) * n⌋₊ := Nat.floor_le_floor (by gcongr)
  have main := patch_burn (s := s n) (σ := σ n) E.dim_pos hlohi hUbox hh0pos hside1
    (G := (F 1 + 1) * M n) (t0 := u n) (fun t ht => hD t (by omega)) ?_ ?_
  · have h1 : (reg lo hi \ burning (N n) (s n) (σ n) ⌊η * n⌋₊).card ≤ cutVol lo hi h0 := by
      have h2 := Finset.card_le_card (Finset.sdiff_subset_sdiff (le_refl (reg lo hi))
        (burning_mono (N := N n) (s := s n) (σ := σ n) hS))
      exact h2.trans (by omega)
    calc ((reg lo hi \ burning (N n) (s n) (σ n) ⌊η * n⌋₊).card : ℝ) ≤ cutVol lo hi h0 := by
          exact_mod_cast h1
      _ ≤ _ := hV0
  · intro j hj
    have hjr : 2 ^ j * h0 ≤ 2 * r := by have := hJ3 j hj; omega
    have hjr' : ((2 ^ j * h0 : ℕ) : ℝ) ≤ 2 * r := by exact_mod_cast hjr
    set h := ((2 ^ j * h0 : ℕ) : ℝ) with hh
    have hh0h : (h0 : ℝ) ≤ h := by
      rw [hh]; exact_mod_cast Nat.le_mul_of_pos_left h0 (by positivity)
    have h1 : h / 2 * (K * M n) ≤ boxVolume (N n) (h / 2) :=
      hVl (h / 2) (by linarith) (by linarith)
    have h2 : boxVolume (N n) (h / 2) ≤ cutVol lo hi (2 ^ j * h0) := by
      refine boxVolume_le_cutVol (by positivity) (by rw [← hh]; linarith [h0.cast_nonneg (α := ℝ)])
        fun i => ?_
      refine le_trans ?_ (Nat.cast_le.2 (hside2 i))
      push_cast
      rw [min_comm]
      exact min_le_min_left _ (by linarith)
    refine le_trans ?_ (h1.trans h2)
    have h3 : ((2 ^ (j + 1) * h0 : ℕ) : ℝ) = 2 * h := by rw [hh]; push_cast; ring
    rw [h3]
    have h4 : 16 * c1 * (F 1 + 1) ≤ K := by linarith
    have hhnn : 0 ≤ h := by linarith [h0.cast_nonneg (α := ℝ)]
    calc 4 * (c1 * (2 * h)) * ((F 1 + 1) * M n) = h / 2 * (16 * c1 * (F 1 + 1) * M n) := by ring
      _ ≤ _ := by gcongr
  · have h1 : burning (N n) (s n) (σ n) (u n) ∩ reg lo hi = burning (N n) (s n) (σ n) (u n) := by
      refine Finset.inter_eq_left.2 fun v hv => mem_reg.2 fun i => ?_
      have h2 := nd_le_of_mem_burning hv
      have h3 : u n ≤ r := Nat.le_floor (by nlinarith)
      have h4 := mem_box.1 (burning_subset hsn _ hv) i
      have h5 : (s n i - v i) + (v i - s n i) ≤ nd (s n) v :=
        Finset.single_le_sum (f := fun i => (s n i - v i) + (v i - s n i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [hlo, hhi, patchLo, patchHi]
      omega
    rw [h1]
    rw [le_div_iff₀ hP] at hub'
    have h2 := hV0.trans hub'
    have h3 : cutVol lo hi h0 ≤ (burning (N n) (s n) (σ n) (u n)).card := by exact_mod_cast h2
    omega

/-- **Almost all vertices burn near their distance time.** The estimate (5) of the written proof. -/
theorem burn_most [L.NeBot] (E : Setting L N s a z g M F α) {σ : ℕ → Strategy d}
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) {η : ℝ} (hη : 0 < η)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in L,
      (((box (N n)).filter fun v => v ∉ burning (N n) (s n) (σ n) (nd (s n) v + ⌊η * n⌋₊)).card : ℝ)
        ≤ δ * (box (N n)).card := by
  obtain ⟨ε, K, hε, hK, hpatch⟩ := E.patch_time hσ hesc (lt_min hη one_pos) (min_le_right η 1)
  obtain ⟨B, hB1, hB⟩ := E.sides
  set K' := ⌈2 * B / ε⌉₊ with hK'
  set A : ℝ := (((2 * K' + 1) ^ d : ℕ) : ℝ) with hA
  have hApos : 0 < A := by rw [hA]; exact_mod_cast (by positivity : 0 < (2 * K' + 1) ^ d)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast E.dim_pos
  have hL : (0 : ℝ) ≤ 1 + d * B := by positivity
  set C := F (1 + d * B) + 1 with hC
  have hCpos : 0 < C := by have := E.F_nonneg hL; linarith
  filter_upwards [hpatch, hB, E.ignition, E.defended_le hσ hL one_pos, E.ge 1, E.ge (2 / ε),
    E.product_small (show 0 < δ / (2 * A * K) by positivity),
    E.nM_small (show 0 < δ / (2 * A * (d * B * C)) by positivity), E.M_pos]
    with n h1 h2 h3 h4 h5 h6 h7 h8 h9
  set r := ⌊ε * n⌋₊ with hr
  have hεn : 2 ≤ ε * n := by rwa [div_le_iff₀' hε] at h6
  have hr1 : ε * n < r + 1 := Nat.lt_floor_add_one _
  have hr0 : 0 < r := Nat.floor_pos.2 (by linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  have hrK : ∀ i, N n i ≤ K' * r := by
    intro i
    have : (N n i : ℝ) ≤ ((K' * r : ℕ) : ℝ) := by
      push_cast
      calc (N n i : ℝ) ≤ B * n := h2 i
        _ = 2 * B / ε * (ε * n / 2) := by field_simp
        _ ≤ K' * r := by
            gcongr
            · exact Nat.le_ceil _
            · linarith
    exact_mod_cast this
  set Λ := ⌊(d * B) * n⌋₊ with hΛ
  have hΛ' : (Λ : ℝ) ≤ d * B * n := Nat.floor_le (by positivity)
  have hnd : ∀ v ∈ box (N n), nd (s n) v ≤ Λ := by
    intro v hv
    refine Nat.le_floor ?_
    unfold nd
    push_cast
    calc ∑ i, (((s n i - v i : ℕ) : ℝ) + ((v i - s n i : ℕ) : ℝ)) ≤ ∑ _i : Fin d, B * n := by
          refine Finset.sum_le_sum fun i _ => le_trans ?_ (h2 i)
          have := mem_box.1 hv i; have := mem_box.1 h3 i
          exact_mod_cast (by omega : (s n i - v i) + (v i - s n i) ≤ N n i)
      _ = d * B * n := by simp; ring
  set t1 := ⌊min η 1 * n⌋₊ with ht1
  have key := translate_count (σ := σ n) h3 hr0 hrK t1 Λ hnd
  have h10 : ((defended (σ n) (t1 + Λ)).card : ℝ) ≤ C * M n := by
    refine h4 _ (Nat.le_floor ?_)
    push_cast
    have : (t1 : ℝ) ≤ min η 1 * n := Nat.floor_le (by positivity)
    have h11 : min η 1 * n ≤ 1 * n := by gcongr; exact min_le_right _ _
    linarith
  have h12 : ((box (N n)).filter fun v =>
      v ∉ burning (N n) (s n) (σ n) (nd (s n) v + ⌊η * n⌋₊)).card
      ≤ ((box (N n)).filter fun v => v ∉ burning (N n) (s n) (σ n) (nd (s n) v + t1)).card := by
    refine Finset.card_le_card fun v hv => ?_
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨hv.1, fun h => hv.2 (burning_mono ?_ h)⟩
    have : t1 ≤ ⌊η * n⌋₊ := Nat.floor_le_floor (by gcongr; exact min_le_left _ _)
    omega
  set W : ℝ := ((box (N n)).card : ℝ) with hW
  have hsum : (Λ : ℝ) * (defended (σ n) (t1 + Λ)).card ≤ d * B * C * (n * M n) := by
    calc _ ≤ d * B * n * (C * M n) := by gcongr
      _ = _ := by ring
  calc _ ≤ (((2 * K' + 1) ^ d * ((reg (patchLo (s n) r) (patchHi (N n) (s n) r) \
        burning (N n) (s n) (σ n) t1).card + Λ * (defended (σ n) (t1 + Λ)).card) : ℕ) : ℝ) := by
        exact_mod_cast h12.trans key
    _ = A * ((reg (patchLo (s n) r) (patchHi (N n) (s n) r) \
        burning (N n) (s n) (σ n) t1).card + Λ * (defended (σ n) (t1 + Λ)).card) := by
        rw [hA]; push_cast; ring
    _ ≤ A * (K * (δ / (2 * A * K) * W) + d * B * C * (δ / (2 * A * (d * B * C)) * W)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (h1.trans ?_) (hsum.trans ?_)) hApos.le
        · exact mul_le_mul_of_nonneg_left h7 (by linarith)
        · exact mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = δ * W := by
        have : d * B * C ≠ 0 := by positivity
        field_simp
        ring

end Setting

end SharpClassificationSavingProfilesUnrestricted
