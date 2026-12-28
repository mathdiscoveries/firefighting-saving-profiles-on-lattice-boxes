/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Escape

/-!
# Exact values at the next strengths

Section 9 of the written proof. The lower bounds on the number of burnt vertices come from the
cone estimates, and the upper bounds from three explicit plans that confine the fire to one vertex,
to two vertices, or to a straight segment across the shortest side.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

/-! ### Confining a fire -/

/-- Used to confine the fire in the three plans. -/
theorem burning_repair_subset {N : Fin d → ℕ} {s : Vertex d} {π : Strategy d}
    {F : ℕ → Finset (Vertex d)} (h0 : s ∈ F 0) (hF : Monotone F)
    (hstep : ∀ t, ∀ v ∈ F t, ∀ w ∈ box N, Adj v w → w ∉ F (t + 1) → ∃ t' ≤ t, w ∈ π t') (t : ℕ) :
    burning N s (repair N s π) t ⊆ F t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | t
    · simpa [burning] using h0
    · intro w hw
      by_contra hwF
      rcases mem_burning_succ.1 hw with h | ⟨h1, h2, v, hv, hvw⟩
      · exact hwF (hF (Nat.le_succ t) (ih t (by omega) h))
      · obtain ⟨t', ht', hwt⟩ := hstep t v (ih t (by omega) hv) w h1 hvw hwF
        refine h2 (defended_mono ht' (mem_defended_repair hwt h1 fun h => hwF ?_))
        exact hF (by omega) (ih t' (by omega) h)

theorem card_saved_add_burning_le {N : Fin d → ℕ} {s : Vertex d} {σ : Strategy d}
    (hs : s ∈ box N) (t : ℕ) : (saved N s σ).card + (burning N s σ t).card ≤ (box N).card := by
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (burning_subset hs t))
  · rw [Finset.disjoint_left]
    exact fun v hv => (mem_saved.1 hv).2 t

/-- Turns a count of burnt vertices into an upper bound on the maximum. -/
theorem maxSaved_add_le {N : Fin d → ℕ} {s : Vertex d} {g : ℕ → ℕ} {m : ℕ} (hs : s ∈ box N)
    (h : ∀ σ : Strategy d, IsLegal N s g σ → ∃ t, m ≤ (burning N s σ t).card) :
    maxSaved N s g + m ≤ (box N).card := by
  obtain ⟨σ, h1, h2⟩ := exists_maxSaved N s g
  obtain ⟨t, ht⟩ := h σ h1
  have := card_saved_add_burning_le (σ := σ) hs t
  omega

/-- Turns a confining plan into a lower bound on the maximum. -/
theorem le_maxSaved_add {N : Fin d → ℕ} {s : Vertex d} {g : ℕ → ℕ} {π : Strategy d}
    {F : ℕ → Finset (Vertex d)} {E : Finset (Vertex d)} (hg : ∀ t, (π t).card ≤ g t)
    (h0 : s ∈ F 0) (hF : Monotone F)
    (hstep : ∀ t, ∀ v ∈ F t, ∀ w ∈ box N, Adj v w → w ∉ F (t + 1) → ∃ t' ≤ t, w ∈ π t')
    (hE : ∀ t, F t ⊆ E) : (box N).card ≤ maxSaved N s g + E.card := by
  have h1 := saved_card_le_maxSaved (repair_legal (N := N) (s := s) hg)
  have h2 : box N ⊆ saved N s (repair N s π) ∪ E := by
    intro v hv
    rw [Finset.mem_union]
    by_cases hvE : v ∈ E
    · exact Or.inr hvE
    · exact Or.inl (mem_saved.2 ⟨hv, fun t ht =>
        hvE (hE t (burning_repair_subset h0 hF hstep t ht))⟩)
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  omega

/-! ### Neighbours -/

/-- The neighbours of `v` in the box. -/
noncomputable def nbrs (N : Fin d → ℕ) (v : Vertex d) : Finset (Vertex d) := (box N).filter (Adj v)

theorem mem_nbrs {N : Fin d → ℕ} {v w : Vertex d} : w ∈ nbrs N v ↔ w ∈ box N ∧ Adj v w := by
  simp [nbrs]

/-- Increases coordinate `i` of `v` by one if `b` holds, and otherwise subtracts one, stopping at
zero. -/
noncomputable def beside (v : Vertex d) (i : Fin d) (b : Prop) : Vertex d :=
  Function.update v i (if b then v i + 1 else v i - 1)

theorem eq_beside {v w : Vertex d} {i : Fin d} {b : Prop}
    (hb : b → w i = v i + 1) (hnb : ¬ b → w i = v i - 1) (h2 : ∀ j, j ≠ i → v j = w j) :
    beside v i b = w := by
  funext j
  by_cases hj : j = i
  · subst hj
    by_cases h : b
    · simp [beside, h, hb h]
    · simp [beside, h, hnb h]
  · simp [beside, hj, h2 j hj]

theorem card_nbrs_le {N : Fin d → ℕ} {v : Vertex d} {Fr : Finset (Fin d)}
    (h : ∀ i ∉ Fr, v i = 0 ∨ v i = N i - 1) : (nbrs N v).card ≤ d + Fr.card := by
  have hsub : nbrs N v ⊆ (Finset.univ.image fun i => beside v i (v i = 0)) ∪
      Fr.image fun i => beside v i (v i ≠ 0) := by
    intro w hw
    obtain ⟨hw, i, h1, h2⟩ := mem_nbrs.1 hw
    have hwi := mem_box.1 hw i
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hc : (v i = 0 → w i = v i + 1) ∧ (¬ v i = 0 → w i = v i - 1)
    · exact Or.inl ⟨i, Finset.mem_univ i, eq_beside hc.1 hc.2 h2⟩
    · right
      refine ⟨i, ?_, eq_beside (by omega) (by omega) h2⟩
      by_contra hi
      have h3 := h i hi
      omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_image_le.trans ?_) Finset.card_image_le))
  simp

/-- Counts the placements of one turn in the plan along a line. -/
theorem card_nbrs_off_le {N : Fin d → ℕ} {v : Vertex d} (i : Fin d)
    (h : ∀ j, j ≠ i → v j = 0 ∨ v j = N j - 1) :
    ((nbrs N v).filter fun w => w i = v i).card ≤ d - 1 := by
  have hsub : ((nbrs N v).filter fun w => w i = v i) ⊆
      (Finset.univ.erase i).image fun j => beside v j (v j = 0) := by
    intro w hw
    obtain ⟨hw, hwi⟩ := Finset.mem_filter.1 hw
    obtain ⟨hw, j, h1, h2⟩ := mem_nbrs.1 hw
    have hwj := mem_box.1 hw j
    have hji : j ≠ i := by rintro rfl; omega
    refine Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩, ?_⟩
    have := h j hji
    exact eq_beside (by omega) (by omega) h2
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [Finset.card_erase_of_mem]

/-! ### The three plans -/

/-- The strategy of Section 9 for `k ≥ d + f`. -/
theorem plan_one {N : Fin d → ℕ} {s : Vertex d} {k : ℕ} (hk : (nbrs N s).card ≤ k) :
    (box N).card ≤ maxSaved N s (fun _ => k) + 1 := by
  refine le_maxSaved_add (π := fun t => if t = 0 then nbrs N s else ∅) (F := fun _ => {s})
    (E := {s}) (fun t => ?_) (by simp) (fun _ _ _ => le_rfl) ?_ (fun _ => le_rfl)
  · by_cases h : t = 0 <;> simp [h, hk]
  · intro t v hv w hw hvw _
    rw [Finset.mem_singleton] at hv
    subst hv
    exact ⟨0, Nat.zero_le t, by simpa using mem_nbrs.2 ⟨hw, hvw⟩⟩

/-- The strategy of Section 9 for `f ≥ 1` and `k = d + f - 1`. -/
theorem plan_two {N : Fin d → ℕ} {s u : Vertex d} {k : ℕ} (hs : s ∈ box N) (hu : u ∈ box N)
    (hsu : Adj s u) (h1 : (nbrs N s).card ≤ k + 1) (h2 : (nbrs N u).card ≤ k + 1) :
    (box N).card ≤ maxSaved N s (fun _ => k) + 2 := by
  have h3 : ((nbrs N s).erase u).card ≤ k := by
    rw [Finset.card_erase_of_mem (mem_nbrs.2 ⟨hu, hsu⟩)]; omega
  have h4 : ((nbrs N u).erase s).card ≤ k := by
    rw [Finset.card_erase_of_mem (mem_nbrs.2 ⟨hs, hsu.symm⟩)]; omega
  refine (le_maxSaved_add (g := fun _ => k)
    (π := fun t => if t = 0 then (nbrs N s).erase u else if t = 1 then (nbrs N u).erase s else ∅)
    (F := fun t => if t = 0 then {s} else {s, u})
    (E := {s, u}) (fun t => ?_) (by simp) (fun a b hab => ?_) ?_ fun t => ?_).trans
      (Nat.add_le_add_left Finset.card_le_two _)
  · by_cases h : t = 0
    · simpa [h] using h3
    · by_cases h' : t = 1
      · simpa [h'] using h4
      · simp [h, h']
  · by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [ha, hb]
    · have hb : b ≠ 0 := by omega
      simp [ha, hb]
  · intro t v hv w hw hvw hwF
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hwF
    by_cases hvs : v = s
    · subst hvs
      refine ⟨0, Nat.zero_le t, ?_⟩
      simpa using ⟨hwF.2, mem_nbrs.2 ⟨hw, hvw⟩⟩
    · by_cases ht : t = 0
      · simp [ht, hvs] at hv
      · simp only [ht, ite_false, Finset.mem_insert, hvs, Finset.mem_singleton, false_or] at hv
        subst hv
        refine ⟨1, by omega, ?_⟩
        simpa using ⟨hwF.1, mem_nbrs.2 ⟨hw, hvw⟩⟩
  · by_cases h : t = 0 <;> simp [h]

/-- The vertex at distance `j` from the corner `s` along coordinate `i`. -/
noncomputable def along (N : Fin d → ℕ) (s : Vertex d) (i : Fin d) (j : ℕ) : Vertex d :=
  Function.update s i (if s i = 0 then j else N i - 1 - j)

/-- The strategy of Section 9 for `f = 0` and `k = d - 1`. -/
theorem plan_line {N : Fin d → ℕ} {s : Vertex d} (hs : s ∈ box N)
    (hc : ∀ i, s i = 0 ∨ s i = N i - 1) (i : Fin d) :
    (box N).card ≤ maxSaved N s (fun _ => d - 1) + (N i - 1 + 1) := by
  have hself : ∀ j, along N s i j i = if s i = 0 then j else N i - 1 - j := fun j => by
    simp [along]
  have hoff : ∀ j l, l ≠ i → along N s i j l = s l := fun j l hl => by simp [along, hl]
  have hsi := mem_box.1 hs i
  refine (le_maxSaved_add (g := fun _ => d - 1)
    (π := fun t => if t ≤ N i - 1 then
      (nbrs N (along N s i t)).filter fun w => w i = along N s i t i else ∅)
    (F := fun t => (Finset.range (min t (N i - 1) + 1)).image (along N s i))
    (E := (Finset.range (N i - 1 + 1)).image (along N s i)) (fun t => ?_) ?_ (fun a b hab => ?_) ?_
    fun t => ?_).trans (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _)
  · by_cases h : t ≤ N i - 1
    · simp only [h, ite_true]
      exact card_nbrs_off_le i fun j hj => by rw [hoff t j hj]; exact hc j
    · simp [h]
  · refine Finset.mem_image.2 ⟨0, by simp, ?_⟩
    funext l
    by_cases hl : l = i
    · subst hl
      rw [hself]
      have := hc l
      split_ifs <;> omega
    · exact hoff 0 l hl
  · exact Finset.image_subset_image (Finset.range_mono (by omega))
  · intro t v hv w hw hvw hwF
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    have hj' := Finset.mem_range.1 hj
    have hjl : j ≤ N i - 1 := by omega
    by_cases hwi : w i = along N s i j i
    · refine ⟨j, by omega, ?_⟩
      simp only [hjl, ite_true]
      exact Finset.mem_filter.2 ⟨mem_nbrs.2 ⟨hw, hvw⟩, hwi⟩
    · -- a neighbour on the segment
      exfalso
      obtain ⟨l, h1, h2⟩ := hvw
      obtain rfl : l = i := by
        by_contra hli
        exact hwi (h2 i (Ne.symm hli)).symm
      have hwl := mem_box.1 hw l
      have hwj : ∃ j' < min (t + 1) (N l - 1) + 1, along N s l j' l = w l := by
        rw [hself] at h1
        by_cases h0 : s l = 0
        · simp only [h0, ite_true] at h1
          refine ⟨w l, by omega, by rw [hself]; simp [h0]⟩
        · simp only [h0, ite_false] at h1
          refine ⟨N l - 1 - w l, by omega, ?_⟩
          rw [hself]
          simp only [h0, ite_false]
          omega
      obtain ⟨j', hj1, hj2⟩ := hwj
      refine hwF (Finset.mem_image.2 ⟨j', Finset.mem_range.2 hj1, funext fun m => ?_⟩)
      by_cases hm : m = l
      · rw [hm, hj2]
      · rw [hoff j' m hm, ← hoff j m hm, h2 m hm]
  · exact Finset.image_subset_image (Finset.range_mono (by omega))

/-! ### The theorem -/

/-- **The next strengths.** Let every side tend to infinity, and let every coordinate of the
ignition either recede from both endpoints or be an endpoint for every `n ≥ 1`. Let `f` be the
number of coordinates that recede. For all sufficiently large `n`:

* if `f ≥ 1` and `k = d + f - 1`, then `S_n = |Q_n| - 2`;
* if `f = 0` and `k = d - 1`, then `S_n = |Q_n| - 1 - minᵢ (N n i - 1)`;
* if `k ≥ d + f`, then `S_n = |Q_n| - 1`.

The equations are written without subtraction from `|Q_n|`, and `⨅ i` is a minimum over the finite,
nonempty set of coordinates. No limits `a` and `z` are needed. -/
theorem exact_next_strengths {d : ℕ} (hd : 2 ≤ d) (N : ℕ → Fin d → ℕ) (s : ℕ → Vertex d)
    (hs : ∀ n, 1 ≤ n → s n ∈ box (N n))
    (hN : ∀ i, Tendsto (fun n => N n i) atTop atTop)
    (hends : ∀ i ∉ freeCoordinates N s, ∀ n, 1 ≤ n → s n i = 0 ∨ s n i = N n i - 1) :
    (1 ≤ (freeCoordinates N s).card → ∀ᶠ n in atTop,
      maxSaved (N n) (s n) (fun _ => d + (freeCoordinates N s).card - 1) + 2 =
        (box (N n)).card) ∧
    ((freeCoordinates N s).card = 0 → ∀ᶠ n in atTop,
      maxSaved (N n) (s n) (fun _ => d - 1) + 1 + (⨅ i, (N n i - 1)) = (box (N n)).card) ∧
    (∀ k : ℕ, d + (freeCoordinates N s).card ≤ k → ∀ᶠ n in atTop,
      maxSaved (N n) (s n) (fun _ => k) + 1 = (box (N n)).card) := by
  refine ⟨fun hf => ?_, fun hf => ?_, fun k hk => ?_⟩
  · obtain ⟨i, hi⟩ := Finset.card_pos.1 hf
    filter_upwards [eventually_fits hs hN 1, eventually_ge_atTop 1] with n ⟨sg, h1⟩ hn
    have hb := hs n hn
    refine le_antisymm (maxSaved_add_le hb fun σ hσ => ⟨1, ?_⟩) ?_
    · have h2 := h1.sum_fire_le (σ := σ) le_rfl
      have h3 := h1.coneMass_one (σ := σ) (d + (freeCoordinates N s).card - 1)
      have h4 := h1.coneMass_le hσ le_rfl
      rw [Finset.sum_range_succ, Finset.sum_range_one, h1.fireLayer_zero,
        Finset.card_singleton] at h2
      omega
    · have h5 := h1.free i hi
      have hue : ∀ j, j ≠ i → Function.update (s n) i (s n i + 1) j = s n j := fun j hj =>
        Function.update_of_ne hj _ _
      refine plan_two (u := Function.update (s n) i (s n i + 1)) hb (mem_box.2 fun j => ?_)
        ⟨i, Or.inl (by simp), fun j hj => (hue j hj).symm⟩ ?_ ?_
      · by_cases hj : j = i
        · subst hj; simpa using h5.2
        · rw [hue j hj]; exact mem_box.1 hb j
      · have := card_nbrs_le (N := N n) fun j hj => hends j hj n hn
        omega
      · have := card_nbrs_le (N := N n) (v := Function.update (s n) i (s n i + 1))
          (Fr := freeCoordinates N s) fun j hj => by
            rw [hue j (fun h => hj (h ▸ hi))]; exact hends j hj n hn
        omega
  · have hF : freeCoordinates N s = ∅ := Finset.card_eq_zero.1 hf
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hb := hs n hn
    have hc : ∀ i, s n i = 0 ∨ s n i = N n i - 1 := fun i => hends i (by simp [hF]) n hn
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => N n i - 1)
    have hle : ∀ j, (⨅ i, (N n i - 1)) ≤ N n j - 1 := fun j =>
      ciInf_le (OrderBot.bddBelow _) j
    set l := ⨅ i, (N n i - 1) with hl
    refine le_antisymm ?_ ?_
    · rw [add_assoc, add_comm 1 l]
      refine maxSaved_add_le hb fun σ hσ => ⟨l, ?_⟩
      have hfit : Fits (N n) (s n) ∅ (fun i => if s n i = 0 then 1 else -1) l := by
        refine ⟨mem_box.1 hb, by simp, fun j => ?_⟩
        have h1 := mem_box.1 hb j
        have h2 := hle j
        have h3 := hc j
        by_cases h : s n j = 0
        · left; exact ⟨by simp [h], by omega⟩
        · right; exact ⟨by simp [h], by omega⟩
      exact hfit.burning_lower (by omega) hσ
    · have h1 := plan_line hb hc i
      omega
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hb := hs n hn
    refine le_antisymm (maxSaved_add_le hb fun σ _ => ⟨0, by simp [burning]⟩) (plan_one ?_)
    exact (card_nbrs_le fun j hj => hends j hj n hn).trans hk

end SharpClassificationSavingProfilesUnrestricted
