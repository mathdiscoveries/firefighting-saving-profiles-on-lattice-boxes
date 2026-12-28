/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Basic facts about the process

Distances, the growth of the burning set, the counting of shortest paths that are cut by
defended vertices, and the repair of an arbitrary plan into a legal strategy.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

theorem mem_box {N : Fin d → ℕ} {v : Vertex d} : v ∈ box N ↔ ∀ i, v i < N i := by
  simp [box]

theorem card_box (N : Fin d → ℕ) : (box N).card = ∏ i, N i := by
  simp [box]

/-- The graph distance `∑ᵢ |v i - w i|` of two vertices, as a natural number. -/
def nd (v w : Vertex d) : ℕ := ∑ i, ((v i - w i) + (w i - v i))

theorem nd_comm (v w : Vertex d) : nd v w = nd w v :=
  Finset.sum_congr rfl fun _ _ => add_comm _ _

@[simp] theorem nd_self (v : Vertex d) : nd v v = 0 := by simp [nd]

theorem nd_triangle (u v w : Vertex d) : nd u w ≤ nd u v + nd v w := by
  unfold nd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by omega

theorem nd_cast (v w : Vertex d) : (nd v w : ℝ) = ∑ i, |(v i : ℝ) - w i| := by
  unfold nd
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (v i) (w i) with h | h
  · have h' : (v i : ℝ) ≤ w i := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    simp
  · have h' : (w i : ℝ) ≤ v i := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg (by linarith)]
    simp

theorem Adj.symm {v w : Vertex d} (h : Adj v w) : Adj w v := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, h1.symm, fun j hj => (h2 j hj).symm⟩

theorem Adj.nd_eq {v w : Vertex d} (h : Adj v w) : nd v w = 1 := by
  obtain ⟨i, h1, h2⟩ := h
  unfold nd
  rw [Finset.sum_eq_single i]
  · omega
  · intro j _ hj
    simp [h2 j hj]
  · simp

theorem Adj.ne {v w : Vertex d} (h : Adj v w) : v ≠ w := by
  rintro rfl
  have := h.nd_eq
  simp at this

/-- The box `∏ᵢ [lo i, hi i)` of vertices. -/
def reg (lo hi : Fin d → ℕ) : Finset (Vertex d) :=
  Fintype.piFinset fun i => Finset.Ico (lo i) (hi i)

theorem mem_reg {lo hi : Fin d → ℕ} {v : Vertex d} :
    v ∈ reg lo hi ↔ ∀ i, lo i ≤ v i ∧ v i < hi i := by
  simp [reg]

theorem card_reg (lo hi : Fin d → ℕ) : (reg lo hi).card = ∏ i, (hi i - lo i) := by
  simp [reg]

/-- The vertices of `U` outside `X` that are adjacent to a vertex of `X`. -/
noncomputable def outer (U X : Finset (Vertex d)) : Finset (Vertex d) :=
  U.filter fun w => w ∉ X ∧ ∃ v ∈ X, Adj v w

theorem mem_outer {U X : Finset (Vertex d)} {w : Vertex d} :
    w ∈ outer U X ↔ w ∈ U ∧ w ∉ X ∧ ∃ v ∈ X, Adj v w := by simp [outer]

/-! ### Defended and burning sets -/

section process
variable {N : Fin d → ℕ} {s : Vertex d} {g : ℕ → ℕ} {σ : Strategy d}

theorem mem_defended {t : ℕ} {v : Vertex d} : v ∈ defended σ t ↔ ∃ t' ≤ t, v ∈ σ t' := by
  simp [defended]

theorem defended_mono : Monotone (defended σ) := fun a b hab v hv => by
  rw [mem_defended] at *
  obtain ⟨t, h1, h2⟩ := hv
  exact ⟨t, h1.trans hab, h2⟩

theorem IsLegal.card_defended (h : IsLegal N s g σ) (t : ℕ) :
    (defended σ t).card ≤ ∑ t' ∈ Finset.range (t + 1), g t' :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t' _ => h.card_le t')

theorem IsLegal.defended_subset (h : IsLegal N s g σ) (t : ℕ) : defended σ t ⊆ box N := by
  intro v hv
  obtain ⟨t', _, h2⟩ := mem_defended.1 hv
  exact h.subset_box t' h2

theorem burning_succ (t : ℕ) : burning N s σ (t + 1) = burning N s σ t ∪
    (box N).filter fun w => w ∉ defended σ t ∧ ∃ v ∈ burning N s σ t, Adj v w := rfl

theorem burning_mono : Monotone (burning N s σ) :=
  monotone_nat_of_le_succ fun t => by rw [burning_succ]; exact Finset.subset_union_left

theorem ignition_mem_burning (t : ℕ) : s ∈ burning N s σ t :=
  burning_mono (Nat.zero_le t) (by simp [burning])

theorem burning_subset (hs : s ∈ box N) (t : ℕ) : burning N s σ t ⊆ box N := by
  induction t with
  | zero => simpa [burning] using hs
  | succ t ih =>
    rw [burning_succ]
    exact Finset.union_subset ih (Finset.filter_subset _ _)

theorem mem_burning_succ {t : ℕ} {w : Vertex d} : w ∈ burning N s σ (t + 1) ↔
    w ∈ burning N s σ t ∨ (w ∈ box N ∧ w ∉ defended σ t ∧ ∃ v ∈ burning N s σ t, Adj v w) := by
  rw [burning_succ]; simp

/-- The step along an edge in the path arguments of the written proof. -/
theorem burning_step {t : ℕ} {v w : Vertex d} (hv : v ∈ burning N s σ t) (h : Adj v w)
    (hw : w ∈ box N) (hD : w ∉ defended σ t) : w ∈ burning N s σ (t + 1) :=
  mem_burning_succ.2 (Or.inr ⟨hw, hD, v, hv, h⟩)

theorem nd_le_of_mem_burning {t : ℕ} {v : Vertex d} (hv : v ∈ burning N s σ t) : nd s v ≤ t := by
  induction t generalizing v with
  | zero => simp [burning] at hv; simp [hv]
  | succ t ih =>
    rcases mem_burning_succ.1 hv with h | ⟨_, _, u, hu, huv⟩
    · exact (ih h).trans (Nat.le_succ t)
    · have := nd_triangle s u v
      rw [huv.nd_eq] at this
      have := ih hu
      omega

/-- Needed to count defended vertices among the unburnt ones. -/
theorem IsLegal.not_burning (h : IsLegal N s g σ) {t : ℕ} {v : Vertex d}
    (hv : v ∈ defended σ t) (t' : ℕ) : v ∉ burning N s σ t' := by
  obtain ⟨t0, _, h0⟩ := mem_defended.1 hv
  have key : ∀ k, v ∉ burning N s σ (t0 + k) := by
    intro k
    induction k with
    | zero => exact h.unburnt t0 v h0
    | succ k ih =>
      intro hb
      rcases mem_burning_succ.1 hb with h1 | ⟨_, h2, _⟩
      · exact ih h1
      · exact h2 (mem_defended.2 ⟨t0, Nat.le_add_right t0 k, h0⟩)
  exact fun hb => key t' (burning_mono (Nat.le_add_left t' t0) hb)

theorem mem_saved {v : Vertex d} : v ∈ saved N s σ ↔ v ∈ box N ∧ ∀ t, v ∉ burning N s σ t := by
  simp [saved]

/-- Needed for strategies that copy a prefix, as in Section 7 of the written proof. -/
theorem burning_congr {σ' : Strategy d} {u : ℕ} (h : ∀ t < u, σ t = σ' t) :
    ∀ t ≤ u, burning N s σ t = burning N s σ' t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have hd : defended σ t = defended σ' t := by
      unfold defended
      exact Finset.biUnion_congr rfl fun x hx => h x (by simp at hx; omega)
    rw [burning_succ, burning_succ, ih (by omega), hd]

/-- The strategy without placements, used for nonemptiness and as an empty prefix. -/
theorem idle_legal (N : Fin d → ℕ) (s : Vertex d) (g : ℕ → ℕ) :
    IsLegal N s g (fun _ => ∅) := ⟨by simp, by simp, by simp, by simp⟩

theorem saved_card_le_maxSaved (h : IsLegal N s g σ) : (saved N s σ).card ≤ maxSaved N s g :=
  le_csSup ⟨(box N).card, by
    rintro m ⟨σ, _, rfl⟩; exact Finset.card_le_card (Finset.filter_subset _ _)⟩ ⟨σ, h, rfl⟩

theorem exists_maxSaved (N : Fin d → ℕ) (s : Vertex d) (g : ℕ → ℕ) :
    ∃ σ : Strategy d, IsLegal N s g σ ∧ (saved N s σ).card = maxSaved N s g :=
  Nat.sSup_mem (s := {m : ℕ | ∃ σ : Strategy d, IsLegal N s g σ ∧ (saved N s σ).card = m})
    ⟨_, _, idle_legal N s g, rfl⟩ ⟨(box N).card, by
      rintro m ⟨σ, _, rfl⟩; exact Finset.card_le_card (Finset.filter_subset _ _)⟩

/-! ### Making a plan legal -/

/-- The pair of the burning set and all placements so far, when the plan `π` is followed but
burning vertices, vertices outside the box and earlier placements are skipped. -/
noncomputable def planState (N : Fin d → ℕ) (s : Vertex d) (π : Strategy d) :
    ℕ → Finset (Vertex d) × Finset (Vertex d)
  | 0 => ({s}, ∅)
  | t + 1 =>
    let p := planState N s π t
    let D := p.2 ∪ (π t).filter fun v => v ∈ box N ∧ v ∉ p.1 ∧ v ∉ p.2
    (p.1 ∪ (box N).filter fun w => w ∉ D ∧ ∃ v ∈ p.1, Adj v w, D)

/-- Follows the plan `π` and skips vertices that are outside the box, burning or already defended.
The result is legal when `π` respects the allowance of every turn. -/
noncomputable def repair (N : Fin d → ℕ) (s : Vertex d) (π : Strategy d) : Strategy d := fun t =>
  (π t).filter fun v => v ∈ box N ∧ v ∉ (planState N s π t).1 ∧ v ∉ (planState N s π t).2

theorem planState_eq (π : Strategy d) (t : ℕ) :
    (planState N s π t).1 = burning N s (repair N s π) t ∧
    (planState N s π t).2 = (Finset.range t).biUnion (repair N s π) := by
  induction t with
  | zero => simp [planState, burning]
  | succ t ih =>
    have h2 : (planState N s π (t + 1)).2 = (Finset.range (t + 1)).biUnion (repair N s π) := by
      rw [Finset.range_add_one, Finset.biUnion_insert, ← ih.2, Finset.union_comm]
      rfl
    refine ⟨?_, h2⟩
    rw [burning_succ, ← ih.1, defended, ← h2]
    rfl

theorem mem_repair {π : Strategy d} {t : ℕ} {v : Vertex d} : v ∈ repair N s π t ↔
    v ∈ π t ∧ v ∈ box N ∧ v ∉ burning N s (repair N s π) t ∧ ∀ t' < t, v ∉ repair N s π t' := by
  rw [repair, Finset.mem_filter, (planState_eq π t).1, (planState_eq π t).2]
  simp only [Finset.mem_biUnion, Finset.mem_range, not_exists, not_and]

theorem repair_legal {π : Strategy d} (h : ∀ t, (π t).card ≤ g t) :
    IsLegal N s g (repair N s π) where
  card_le t := (Finset.card_le_card (Finset.filter_subset _ _)).trans (h t)
  subset_box _ _ hv := (mem_repair.1 hv).2.1
  unburnt _ _ hv := (mem_repair.1 hv).2.2.1
  undefended _ t' ht _ hv := (mem_repair.1 hv).2.2.2 t' ht

theorem repair_subset (π : Strategy d) (t : ℕ) : repair N s π t ⊆ π t := Finset.filter_subset _ _

/-- Needed to see that a repaired plan still confines the fire. -/
theorem mem_defended_repair {π : Strategy d} {t : ℕ} {v : Vertex d} (hv : v ∈ π t)
    (hb : v ∈ box N) (hB : v ∉ burning N s (repair N s π) t) :
    v ∈ defended (repair N s π) t := by
  by_cases h : ∃ t' < t, v ∈ repair N s π t'
  · obtain ⟨t', h1, h2⟩ := h
    exact mem_defended.2 ⟨t', h1.le, h2⟩
  · push Not at h
    exact mem_defended.2 ⟨t, le_rfl, mem_repair.2 ⟨hv, hb, hB, h⟩⟩

/-- Needed so that a repaired plan keeps a given prefix, as in Section 7 of the written proof. -/
theorem repair_eq_of_legal (h : IsLegal N s g σ) {π : Strategy d} {u : ℕ}
    (hπ : ∀ t < u, π t = σ t) : ∀ t < u, repair N s π t = σ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hB : burning N s (repair N s π) t = burning N s σ t :=
      burning_congr (u := t) (fun t' h' => ih t' h' (h'.trans ht)) t le_rfl
    ext v
    rw [mem_repair, hπ t ht, hB]
    refine ⟨fun hv => hv.1, fun hv => ⟨hv, h.subset_box t hv, h.unburnt t v hv, ?_⟩⟩
    intro t' ht'
    rw [ih t' ht' (ht'.trans ht)]
    exact h.undefended t t' ht' v hv

end process

/-! ### Counting paths -/

/-- The path count behind the cut estimate and the transport of patches in Section 3 of the written
proof. -/
theorem card_blocked_le {lo hi : Fin d → ℕ} (k : ℕ) (δ : Fin d → ℤ)
    (hδ : ∑ i, (δ i).natAbs = k) (A : ℕ → Finset (Vertex d)) (D : Finset (Vertex d))
    (hstep : ∀ j < k, ∀ v ∈ A j, ∀ w ∈ reg lo hi, Adj v w → w ∉ A (j + 1) → w ∈ D)
    (hA : ∀ j < k, A j ⊆ reg lo hi) :
    ((A 0).filter fun p => ∃ q ∈ reg lo hi, q ∉ A k ∧ ∀ i, (q i : ℤ) = p i + δ i).card
      ≤ k * D.card := by
  induction k generalizing δ with
  | zero =>
    have h0 : ∀ i, δ i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff.1 hδ) i (Finset.mem_univ i)
      simpa using this
    simp only [zero_mul, nonpos_iff_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p hp ⟨q, _, h1, h2⟩
    have : q = p := by
      funext i
      have := h2 i
      rw [h0 i, add_zero] at this
      exact_mod_cast this
    exact h1 (this ▸ hp)
  | succ k ih =>
    -- remove one unit step from the displacement
    obtain ⟨i, hne⟩ : ∃ i, δ i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at hδ
    set e : ℤ := (δ i).sign with he
    have he1 : (δ i - e).natAbs + 1 = (δ i).natAbs := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [he, Int.sign_eq_neg_one_of_neg h]; omega
      · rw [he, Int.sign_eq_one_of_pos h]; omega
    have he2 : (e = 1 ∧ 0 < δ i) ∨ (e = -1 ∧ δ i < 0) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨Int.sign_eq_neg_one_of_neg h, h⟩
      · exact Or.inl ⟨Int.sign_eq_one_of_pos h, h⟩
    set δ' : Fin d → ℤ := Function.update δ i (δ i - e) with hδ'
    have hsum : ∑ j, (δ' j).natAbs = k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hδ ⊢
      have : ∑ j ∈ Finset.univ.erase i, (δ' j).natAbs
          = ∑ j ∈ Finset.univ.erase i, (δ j).natAbs :=
        Finset.sum_congr rfl fun j hj => by
          rw [hδ', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this, hδ', Function.update_self]
      omega
    have ih' := ih δ' hsum (fun j hj => hstep j (by omega)) (fun j hj => hA j (by omega))
    -- the starting points whose translated endpoint belongs to `D`
    set E := (A 0).filter fun p => ∃ q ∈ D, ∀ i, (q i : ℤ) = p i + δ i with hE
    have hEcard : E.card ≤ D.card := by
      refine Finset.card_le_card_of_forall_subsingleton
        (fun p q => ∀ i, (q i : ℤ) = p i + δ i) ?_ ?_
      · intro p hp
        exact (Finset.mem_filter.1 hp).2
      · intro q _ p hp p' hp'
        funext i
        have h1 := hp.2 i
        have h2 := hp'.2 i
        omega
    have hsub : ((A 0).filter fun p => ∃ q ∈ reg lo hi, q ∉ A (k + 1) ∧
          ∀ i, (q i : ℤ) = p i + δ i) ⊆
        ((A 0).filter fun p => ∃ q ∈ reg lo hi, q ∉ A k ∧ ∀ i, (q i : ℤ) = p i + δ' i) ∪ E := by
      intro p hp
      obtain ⟨hp0, q, hq, hqA, hqe⟩ := Finset.mem_filter.1 hp
      have hpR := mem_reg.1 (hA 0 (by omega) hp0)
      have hqR := mem_reg.1 hq
      -- the point before the last step
      set r : Vertex d := Function.update q i ((q i : ℤ) - e).toNat with hr
      have hqi := hqe i
      have hri : ((r i : ℕ) : ℤ) = p i + δ' i := by
        rw [hr, hδ', Function.update_self, Function.update_self]
        rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega
      have hre : ∀ j, (r j : ℤ) = p j + δ' j := by
        intro j
        by_cases hj : j = i
        · rw [hj]; exact hri
        · rw [hr, hδ', Function.update_of_ne hj, Function.update_of_ne hj]; exact hqe j
      have hrR : r ∈ reg lo hi := by
        refine mem_reg.2 fun j => ?_
        by_cases hj : j = i
        · subst hj
          have h3 := hpR j
          have h4 := hqR j
          have h5 : (δ' j) = δ j - e := by rw [hδ', Function.update_self]
          rw [h5] at hri
          rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hri <;> omega
        · rw [hr, Function.update_of_ne hj]; exact hqR j
      have hadj : Adj r q := by
        refine ⟨i, ?_, fun j hj => by rw [hr, Function.update_of_ne hj]⟩
        have h5 : (δ' i) = δ i - e := by rw [hδ', Function.update_self]
        rw [h5] at hri
        rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hri <;> omega
      rw [Finset.mem_union]
      by_cases hrA : r ∈ A k
      · right
        exact Finset.mem_filter.2 ⟨hp0, q, hstep k (by omega) r hrA q hq hadj hqA, hqe⟩
      · left
        exact Finset.mem_filter.2 ⟨hp0, r, hrR, hrA, hre⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ k * D.card + D.card := add_le_add ih' hEcard
      _ = (k + 1) * D.card := by ring

end SharpClassificationSavingProfilesUnrestricted
