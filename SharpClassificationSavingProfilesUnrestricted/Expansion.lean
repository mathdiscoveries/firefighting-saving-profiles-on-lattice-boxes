/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Expansion of finite sets under unit steps

The expansion facts of Section 8 of the written proof, for finite sets of points
`(λ, x)` with a label `λ` and a vector `x` of natural numbers. A unit step raises one entry of `x`
and keeps the label. The label will be a pattern of signs, so points with different labels have
no common successor.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open scoped Classical

variable {d : ℕ} {Λ : Type}

/-- The unit step in coordinate `i`. -/
def sh (i : Fin d) (x : Λ × (Fin d → ℕ)) : Λ × (Fin d → ℕ) :=
  (x.1, Function.update x.2 i (x.2 i + 1))

@[simp] theorem sh_fst (i : Fin d) (x : Λ × (Fin d → ℕ)) : (sh i x).1 = x.1 := rfl

@[simp] theorem sh_self (i : Fin d) (x : Λ × (Fin d → ℕ)) : (sh i x).2 i = x.2 i + 1 := by
  simp [sh]

theorem sh_ne {i j : Fin d} (h : j ≠ i) (x : Λ × (Fin d → ℕ)) : (sh i x).2 j = x.2 j := by
  simp [sh, h]

theorem sh_le (i j : Fin d) (x : Λ × (Fin d → ℕ)) : x.2 j ≤ (sh i x).2 j := by
  by_cases h : j = i
  · subst h; simp
  · rw [sh_ne h]

theorem sh_injective (i : Fin d) : Function.Injective (sh (Λ := Λ) i) := by
  intro x y h
  have h1 : (sh i x).1 = (sh i y).1 := congrArg Prod.fst h
  refine Prod.ext h1 (funext fun j => ?_)
  have h2 : (sh i x).2 j = (sh i y).2 j := by rw [h]
  by_cases hj : j = i
  · subst hj; simpa using h2
  · rwa [sh_ne hj, sh_ne hj] at h2

/-- All successors of the points of `X`. -/
noncomputable def plus (X : Finset (Λ × (Fin d → ℕ))) : Finset (Λ × (Fin d → ℕ)) :=
  X.biUnion fun x => Finset.univ.image fun i => sh i x

theorem mem_plus {X : Finset (Λ × (Fin d → ℕ))} {y : Λ × (Fin d → ℕ)} :
    y ∈ plus X ↔ ∃ x ∈ X, ∃ i, sh i x = y := by simp [plus]

theorem plus_mono {X Y : Finset (Λ × (Fin d → ℕ))} (h : X ⊆ Y) : plus X ⊆ plus Y :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem sh_index_injective (x : Λ × (Fin d → ℕ)) : Function.Injective fun i => sh i x := by
  intro i j h
  by_contra hij
  have h2 : (sh i x).2 i = (sh j x).2 i := congrArg (fun z => z.2 i) h
  rw [sh_self, sh_ne hij] at h2
  omega

theorem card_plus_singleton (x : Λ × (Fin d → ℕ)) : (plus {x}).card = d := by
  rw [plus, Finset.singleton_biUnion, Finset.card_image_of_injective _ (sh_index_injective x)]
  simp

/-- The overlap count behind (15). -/
theorem card_plus_inter_le {x y : Λ × (Fin d → ℕ)} (hxy : x ≠ y) :
    (plus {x} ∩ plus {y}).card ≤ 1 := by
  refine Finset.card_le_one.2 fun z hz z' hz' => ?_
  simp only [Finset.mem_inter, mem_plus, Finset.mem_singleton, exists_eq_left] at hz hz'
  obtain ⟨⟨i, h1⟩, j, h2⟩ := hz
  obtain ⟨⟨i', h3⟩, j', h4⟩ := hz'
  have hij : i ≠ j := by
    rintro rfl
    exact hxy (sh_injective i (h1.trans h2.symm))
  have h5 : (sh i x).2 i = (sh j y).2 i := by rw [h1, h2]
  rw [sh_self, sh_ne hij] at h5
  by_cases hi : i' = i
  · rw [← h1, ← h3, hi]
  · exfalso
    have h6 : (sh i' x).2 i = (sh j' y).2 i := by rw [h3, h4]
    rw [sh_ne (Ne.symm hi)] at h6
    have := sh_le j' i y
    omega

theorem card_plus_pair {x y : Λ × (Fin d → ℕ)} (hxy : x ≠ y) :
    2 * d ≤ (plus {x, y}).card + 1 := by
  have h : plus {x, y} = plus {x} ∪ plus {y} := by simp [plus, Finset.biUnion_insert]
  have h1 := Finset.card_union_add_card_inter (plus {x}) (plus {y})
  rw [h]
  have := card_plus_inter_le hxy
  rw [card_plus_singleton, card_plus_singleton] at h1
  omega

/-- The case of three points in (15). -/
theorem card_plus_triple {x y z : Λ × (Fin d → ℕ)} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 * d ≤ (plus {x, y, z}).card + 3 := by
  have h : plus {x, y, z} = plus {x, y} ∪ plus {z} := by
    ext w; simp [mem_plus, or_assoc]
  have h' : plus {x, y} = plus {x} ∪ plus {y} := by simp [plus, Finset.biUnion_insert]
  have h1 := Finset.card_union_add_card_inter (plus {x, y}) (plus {z})
  have h2 : (plus {x, y} ∩ plus {z}).card ≤ 2 := by
    rw [h', Finset.union_inter_distrib_right]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (card_plus_inter_le hxz) (card_plus_inter_le hyz))
  have h3 := card_plus_pair hxy
  rw [card_plus_singleton] at h1
  rw [h]
  omega

/-- The monotonicity of the minimum excess, by deleting points with largest coordinate `i`. -/
theorem exists_subset_excess (i : Fin d) (X : Finset (Λ × (Fin d → ℕ))) {m : ℕ}
    (hm : m ≤ X.card) :
    ∃ Y ⊆ X, Y.card = m ∧ (plus Y).card + X.card ≤ (plus X).card + m := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  induction k generalizing X with
  | zero => exact ⟨X, subset_rfl, by omega, by omega⟩
  | succ k ih =>
    have hne : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx, hmax⟩ := X.exists_max_image (fun x => x.2 i) hne
    have hc : (X.erase x).card + 1 = X.card := Finset.card_erase_add_one hx
    obtain ⟨Y, h1, h2, h3⟩ := ih (X.erase x) (by omega) (by omega)
    refine ⟨Y, h1.trans (Finset.erase_subset _ _), h2, ?_⟩
    have h4 : (plus (X.erase x)).card + 1 ≤ (plus X).card := by
      rw [← Finset.card_insert_of_notMem (a := sh i x) (s := plus (X.erase x))]
      · refine Finset.card_le_card (Finset.insert_subset (mem_plus.2 ⟨x, hx, i, rfl⟩)
          (plus_mono (Finset.erase_subset _ _)))
      · intro h
        obtain ⟨y, hy, j, hj⟩ := mem_plus.1 h
        obtain ⟨hyx, hyX⟩ := Finset.mem_erase.1 hy
        by_cases hij : j = i
        · subst hij; exact hyx (sh_injective j hj)
        · have h5 : (sh j y).2 i = (sh i x).2 i := by rw [hj]
          rw [sh_self, sh_ne (Ne.symm hij)] at h5
          have := hmax y hyX
          omega
    omega

theorem excess_one (i : Fin d) {X : Finset (Λ × (Fin d → ℕ))} (h : 1 ≤ X.card) :
    d + X.card ≤ (plus X).card + 1 := by
  obtain ⟨Y, _, h2, h3⟩ := exists_subset_excess i X h
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h2
  rwa [card_plus_singleton] at h3

theorem excess_three (i : Fin d) {X : Finset (Λ × (Fin d → ℕ))} (h : 3 ≤ X.card) :
    3 * d + X.card ≤ (plus X).card + 6 := by
  obtain ⟨Y, _, h2, h3⟩ := exists_subset_excess i X h
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h2
  have := card_plus_triple hxy hxz hyz
  omega

/-! ### Three directions -/

/-- The successors in the three directions `i`, `j`, `k`. -/
noncomputable def planeSum (i j k : Fin d) (X : Finset (Λ × (Fin d → ℕ))) :
    Finset (Λ × (Fin d → ℕ)) :=
  X.image (sh i) ∪ X.image (sh j) ∪ X.image (sh k)

theorem mem_tri {i j k : Fin d} {X : Finset (Λ × (Fin d → ℕ))} {y : Λ × (Fin d → ℕ)} :
    y ∈ planeSum i j k X ↔ ∃ x ∈ X, ∃ l, (l = i ∨ l = j ∨ l = k) ∧ sh l x = y := by
  simp only [planeSum, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((⟨x, h1, h2⟩ | ⟨x, h1, h2⟩) | ⟨x, h1, h2⟩)
    · exact ⟨x, h1, i, Or.inl rfl, h2⟩
    · exact ⟨x, h1, j, Or.inr (Or.inl rfl), h2⟩
    · exact ⟨x, h1, k, Or.inr (Or.inr rfl), h2⟩
  · rintro ⟨x, h1, l, rfl | rfl | rfl, h2⟩
    · exact Or.inl (Or.inl ⟨x, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨x, h1, h2⟩)
    · exact Or.inr ⟨x, h1, h2⟩

theorem tri_subset_plus (i j k : Fin d) (X : Finset (Λ × (Fin d → ℕ))) :
    planeSum i j k X ⊆ plus X := fun _ hy => by
  obtain ⟨x, h1, l, _, h2⟩ := mem_tri.1 hy
  exact mem_plus.2 ⟨x, h1, l, h2⟩

/-- The bound `k ≤ B (B - 1) / 2` of the written proof with `B = b + 1`, by removing the row with
smallest coordinate `i`. -/
theorem tri_excess {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ (m : ℕ) (X : Finset (Λ × (Fin d → ℕ))), X.card = m → X.Nonempty →
      ∃ b : ℕ, 1 ≤ b ∧ X.card + b + 1 ≤ (planeSum i j k X).card ∧ 2 * X.card ≤ (b + 1) * b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro X hXm hX
  obtain ⟨x0, hx0, hmin⟩ := X.exists_min_image (fun x => x.2 i) hX
  set c := x0.2 i with hc
  set R := X.filter fun x => x.2 i = c with hR
  set X' := X.filter fun x => ¬ x.2 i = c with hX'
  have hcard : R.card + X'.card = X.card := Finset.card_filter_add_card_filter_not _
  have hx0R : x0 ∈ R := Finset.mem_filter.2 ⟨hx0, rfl⟩
  have hRpos : 1 ≤ R.card := Finset.card_pos.2 ⟨x0, hx0R⟩
  have hX'lt : ∀ x ∈ X', c < x.2 i := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact lt_of_le_of_ne (hmin x h1) (Ne.symm h2)
  set U := planeSum i j k X with hU
  have hUcard : (U.filter fun x => x.2 i = c).card + (U.filter fun x => ¬ x.2 i = c).card
      = U.card := Finset.card_filter_add_card_filter_not _
  -- the lowest row
  have hlow : R.card + 1 ≤ (U.filter fun x => x.2 i = c).card := by
    obtain ⟨y, hy, hymax⟩ := R.exists_max_image (fun x => x.2 j) ⟨x0, hx0R⟩
    have hyn : sh j y ∉ R.image (sh k) := by
      intro h
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 h
      have h5 : (sh k z).2 j = (sh j y).2 j := by rw [hzy]
      rw [sh_self, sh_ne hjk] at h5
      have := hymax z hz
      omega
    rw [← Finset.card_image_of_injective R (sh_injective k), ← Finset.card_insert_of_notMem hyn]
    refine Finset.card_le_card (Finset.insert_subset ?_ ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨mem_tri.2 ⟨y, h1, j, Or.inr (Or.inl rfl), rfl⟩, ?_⟩
      rw [sh_ne hij, h2]
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
      refine Finset.mem_filter.2 ⟨mem_tri.2 ⟨w, h1, k, Or.inr (Or.inr rfl), rfl⟩, ?_⟩
      rw [sh_ne hik, h2]
  -- the rows above, bounded by the successors of the remaining set
  have hhigh1 : (planeSum i j k X').card ≤ (U.filter fun x => ¬ x.2 i = c).card := by
    refine Finset.card_le_card fun z hz => ?_
    obtain ⟨w, hw, l, hl, rfl⟩ := mem_tri.1 hz
    refine Finset.mem_filter.2 ⟨mem_tri.2 ⟨w, (Finset.mem_filter.1 hw).1, l, hl, rfl⟩, ?_⟩
    have := hX'lt w hw
    have := sh_le l i w
    omega
  -- the rows above, bounded with the lines in direction `eᵢ - e_k`
  have hhigh2 : X'.card + R.card ≤ (U.filter fun x => ¬ x.2 i = c).card := by
    set Q := X.filter fun y => sh i y ∉ X.image (sh k) with hQ
    let key : Λ × (Fin d → ℕ) → Λ × (Fin d → ℕ) := fun y =>
      (y.1, Function.update (Function.update y.2 k (y.2 i + y.2 k)) i 0)
    have hRQ : R.card ≤ Q.card := by
      have hinj : Set.InjOn key R := by
        intro x hx y hy hxy
        have hx2 : x.2 i = c := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
        have hy2 : y.2 i = c := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
        have hxy1 : (key x).1 = (key y).1 := congrArg Prod.fst hxy
        refine Prod.ext hxy1 (funext fun l => ?_)
        by_cases hli : l = i
        · rw [hli, hx2, hy2]
        · have h1 : (key x).2 l = (key y).2 l := by rw [hxy]
          simp only [key, Function.update_of_ne hli] at h1
          by_cases hlk : l = k
          · subst hlk
            simp only [Function.update_self] at h1
            omega
          · simpa only [Function.update_of_ne hlk] using h1
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := Q) (f := key))
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      have hxX := (Finset.mem_filter.1 hx).1
      obtain ⟨y, hy, hymax⟩ := (X.filter fun y => key y = key x).exists_max_image
        (fun y => y.2 i) ⟨x, Finset.mem_filter.2 ⟨hxX, rfl⟩⟩
      obtain ⟨hyX, hyk⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hyX, fun h => ?_⟩, hyk⟩
      obtain ⟨w, hw, hwy⟩ := Finset.mem_image.1 h
      have e1 : ∀ l, (sh k w).2 l = (sh i y).2 l := fun l => by rw [hwy]
      have h1 : w.2 i = y.2 i + 1 := by have := e1 i; rwa [sh_self, sh_ne hik] at this
      have h2 : w.2 k + 1 = y.2 k := by
        have := e1 k; rwa [sh_self, sh_ne (Ne.symm hik)] at this
      have hwk : key w = key x := by
        rw [← hyk]
        have hwy1 : (sh k w).1 = (sh i y).1 := congrArg Prod.fst hwy
        refine Prod.ext hwy1 (funext fun l => ?_)
        by_cases hli : l = i
        · subst hli; simp [key]
        · by_cases hlk : l = k
          · subst hlk
            simp only [key, Function.update_of_ne hli, Function.update_self]
            omega
          · have := e1 l
            rw [sh_ne hli, sh_ne hlk] at this
            simp only [key, Function.update_of_ne hli, Function.update_of_ne hlk, this]
      have := hymax w (Finset.mem_filter.2 ⟨hw, hwk⟩)
      omega
    have hdis : Disjoint (X'.image (sh k)) (Q.image (sh i)) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨y, hy, hyw⟩ := Finset.mem_image.1 hz'
      exact (Finset.mem_filter.1 hy).2 (hyw ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.1 hw).1)
    calc X'.card + R.card ≤ X'.card + Q.card := by omega
      _ = (X'.image (sh k) ∪ Q.image (sh i)).card := by
          rw [Finset.card_union_of_disjoint hdis,
            Finset.card_image_of_injective _ (sh_injective k),
            Finset.card_image_of_injective _ (sh_injective i)]
      _ ≤ _ := by
          refine Finset.card_le_card (Finset.union_subset ?_ ?_)
          · intro z hz
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
            refine Finset.mem_filter.2 ⟨mem_tri.2 ⟨w, (Finset.mem_filter.1 hw).1, k,
              Or.inr (Or.inr rfl), rfl⟩, ?_⟩
            rw [sh_ne hik]
            exact (Finset.mem_filter.1 hw).2
          · intro z hz
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
            have hwX := (Finset.mem_filter.1 hw).1
            refine Finset.mem_filter.2 ⟨mem_tri.2 ⟨w, hwX, i, Or.inl rfl, rfl⟩, ?_⟩
            rw [sh_self]
            have := hmin w hwX
            omega
  by_cases hX'e : X'.Nonempty
  · obtain ⟨b, h1, h2, h3⟩ := ih X'.card (by omega) X' rfl hX'e
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le
      (show X.card + (max b (R.card - 1) + 1) + 1 ≤ U.card by omega)
    refine ⟨max b (R.card - 1) + 1, by omega, by omega, ?_⟩
    set B := max b (R.card - 1) with hB
    have h4 : b ≤ B := le_max_left _ _
    have h5 : R.card ≤ B + 1 := by omega
    have h6 : (b + 1) * b ≤ (B + 1) * B := Nat.mul_le_mul (by omega) h4
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hX'e
    rw [hX'e, Finset.card_empty] at hcard hhigh2
    refine ⟨R.card, hRpos, by omega, ?_⟩
    nlinarith

theorem tri_excess_values {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (X : Finset (Λ × (Fin d → ℕ))) :
    (1 ≤ X.card → X.card + 2 ≤ (planeSum i j k X).card) ∧
    (2 ≤ X.card → X.card + 3 ≤ (planeSum i j k X).card) ∧
    (4 ≤ X.card → X.card + 4 ≤ (planeSum i j k X).card) ∧
    (7 ≤ X.card → X.card + 5 ≤ (planeSum i j k X).card) := by
  by_cases hX : X.Nonempty
  · obtain ⟨b, h1, h2, h3⟩ := tri_excess hij hik hjk _ X rfl hX
    refine ⟨fun _ => by omega, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have : 2 ≤ b := by by_contra hb; have : b ≤ 1 := by omega
                         nlinarith
      omega
    · have : 3 ≤ b := by by_contra hb; have : b ≤ 2 := by omega
                         nlinarith
      omega
    · have : 4 ≤ b := by by_contra hb; have : b ≤ 3 := by omega
                         nlinarith
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    simp

/-- Used in place of `ξ₃(5) ≥ 7`. The proof cuts off the slice with largest last coordinate. -/
theorem excess_four {X : Finset (Λ × (Fin 4 → ℕ))} (h : 7 ≤ X.card) :
    X.card + 7 ≤ (plus X).card := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  obtain ⟨x0, hx0, hmax⟩ := X.exists_max_image (fun x => x.2 3) (Finset.card_pos.1 (by omega))
  set P := X.filter fun x => x.2 3 = x0.2 3 with hP
  set X' := X.filter fun x => ¬ x.2 3 = x0.2 3 with hX'
  have hcard : P.card + X'.card = X.card := Finset.card_filter_add_card_filter_not _
  have hPpos : 1 ≤ P.card := Finset.card_pos.2 ⟨x0, Finset.mem_filter.2 ⟨hx0, rfl⟩⟩
  have hcoord : ∀ (Y : Finset (Λ × (Fin 4 → ℕ))), ∀ z ∈ planeSum 0 1 2 Y,
      ∃ y ∈ Y, z.2 3 = y.2 3 := by
    intro Y z hz
    obtain ⟨y, hy, l, hl, rfl⟩ := mem_tri.1 hz
    refine ⟨y, hy, sh_ne ?_ y⟩
    rcases hl with rfl | rfl | rfl <;> decide
  have hup : (planeSum 0 1 2 X).card + P.card ≤ (plus X).card := by
    rw [← Finset.card_image_of_injective P (sh_injective 3), ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset (tri_subset_plus _ _ _ _) fun z hz => ?_)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact mem_plus.2 ⟨y, (Finset.mem_filter.1 hy).1, 3, rfl⟩
    · rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨y, hy, h1⟩ := hcoord X z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz'
      rw [sh_self, (Finset.mem_filter.1 hw).2] at h1
      have := hmax y hy
      omega
  by_cases hP2 : 2 ≤ P.card
  · have := (tri_excess_values h01 h02 h12 X).2.2.2 h
    omega
  · have h1 := (tri_excess_values h01 h02 h12 P).1 hPpos
    have h2 := (tri_excess_values h01 h02 h12 X').2.2.1 (by omega)
    have h3 : (planeSum 0 1 2 P).card + (planeSum 0 1 2 X').card ≤ (planeSum 0 1 2 X).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card (Finset.union_subset ?_ ?_) <;>
        · intro z hz
          obtain ⟨y, hy, l, hl, hz⟩ := mem_tri.1 hz
          exact mem_tri.2 ⟨y, (Finset.mem_filter.1 hy).1, l, hl, hz⟩
      · rw [Finset.disjoint_left]
        intro z hz hz'
        obtain ⟨y, hy, h1⟩ := hcoord _ z hz
        obtain ⟨y', hy', h1'⟩ := hcoord _ z hz'
        exact (Finset.mem_filter.1 hy').2 (by rw [← h1', h1, (Finset.mem_filter.1 hy).2])
    omega

/-- The case distinction behind (18). -/
theorem excess_two_labels {X : Finset (Λ × (Fin 3 → ℕ))} (h : 5 ≤ X.card)
    {x y : Λ × (Fin 3 → ℕ)} (hx : x ∈ X) (hy : y ∈ X) (hxy : x.1 ≠ y.1) :
    X.card + 6 ≤ (plus X).card := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  set P := X.filter fun z => z.1 = x.1 with hP
  set X' := X.filter fun z => ¬ z.1 = x.1 with hX'
  have hcard : P.card + X'.card = X.card := Finset.card_filter_add_card_filter_not _
  have hPpos : 1 ≤ P.card := Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have hX'pos : 1 ≤ X'.card :=
    Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, fun h => hxy h.symm⟩⟩
  have hlab : ∀ (Y : Finset (Λ × (Fin 3 → ℕ))), ∀ z ∈ planeSum 0 1 2 Y, ∃ y ∈ Y, z.1 = y.1 := by
    intro Y z hz
    obtain ⟨y, hy, l, _, rfl⟩ := mem_tri.1 hz
    exact ⟨y, hy, rfl⟩
  have h3 : (planeSum 0 1 2 P).card + (planeSum 0 1 2 X').card ≤ (plus X).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · exact (tri_subset_plus _ _ _ _).trans (plus_mono (Finset.filter_subset _ _))
      · exact (tri_subset_plus _ _ _ _).trans (plus_mono (Finset.filter_subset _ _))
    · rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨y, hy, h1⟩ := hlab _ z hz
      obtain ⟨y', hy', h1'⟩ := hlab _ z hz'
      exact (Finset.mem_filter.1 hy').2 (by rw [← h1', h1, (Finset.mem_filter.1 hy).2])
  have e1 := tri_excess_values h01 h02 h12 P
  have e2 := tri_excess_values h01 h02 h12 X'
  have := e1.1 hPpos
  have := e2.1 hX'pos
  by_cases hP2 : 2 ≤ P.card
  · have := e1.2.1 hP2
    by_cases hX2 : 2 ≤ X'.card
    · have := e2.2.1 hX2
      omega
    · have := e1.2.2.1 (by omega)
      omega
  · have := e2.2.2.1 (by omega)
    omega

end SharpClassificationSavingProfilesUnrestricted
