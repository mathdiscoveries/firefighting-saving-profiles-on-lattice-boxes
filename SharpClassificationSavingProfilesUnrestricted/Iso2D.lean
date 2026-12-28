/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Vertex isoperimetry in the product of a path and a ray

The strip is the set of pairs `(x, y)` of natural numbers with `x < l`, with steps of length one.
`rank2 l` numbers its points by increasing `x + y`, and within one value of `x + y` by decreasing
`x`. The main result `rank2_neighbour_lt` says that the neighbourhood of the first `k` points in
this order is an initial segment that is no larger than the neighbourhood of any set of `k`
points. It is the two-dimensional step of the replacement for the isoperimetric theorem quoted in
Section 4 of the written proof.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

/-- The number of points of the strip `x < l` with `x + y < h`. -/
def tri (l h : ℕ) : ℕ := ∑ u ∈ Finset.range h, min (u + 1) l

theorem tri_succ (l h : ℕ) : tri l (h + 1) = tri l h + min (h + 1) l :=
  Finset.sum_range_succ _ _

theorem tri_mono (l : ℕ) : Monotone (tri l) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem le_tri {l : ℕ} (hl : 0 < l) (h : ℕ) : h ≤ tri l h := by
  induction h with
  | zero => simp
  | succ h ih => rw [tri_succ]; omega

/-- The position of `(x, y)` in the order by increasing sum, larger `x` first. -/
def rank2 (l x y : ℕ) : ℕ := tri l (x + y + 1) - (x + 1)

theorem rank2_bounds {l x y : ℕ} (hx : x < l) :
    tri l (x + y) ≤ rank2 l x y ∧ rank2 l x y < tri l (x + y + 1) ∧
      rank2 l x y + (x + 1) = tri l (x + y + 1) := by
  have := tri_succ l (x + y)
  unfold rank2
  omega

theorem rank2_sum_le {l x y x' y' : ℕ} (hx : x < l) (hx' : x' < l)
    (h : rank2 l x y ≤ rank2 l x' y') : x + y ≤ x' + y' := by
  by_contra hlt
  have h1 := rank2_bounds (y := y) hx
  have h2 := rank2_bounds (y := y') hx'
  have h3 := tri_mono l (show x' + y' + 1 ≤ x + y by omega)
  omega

theorem rank2_inj {l x y x' y' : ℕ} (hx : x < l) (hx' : x' < l)
    (h : rank2 l x y = rank2 l x' y') : x = x' ∧ y = y' := by
  have h1 := rank2_sum_le hx hx' h.le
  have h2 := rank2_sum_le hx' hx h.ge
  have h3 := rank2_bounds (y := y) hx
  have h4 := rank2_bounds (y := y') hx'
  have h5 : x + y = x' + y' := le_antisymm h1 h2
  rw [h5] at h3
  omega

theorem rank2_surj {l : ℕ} (hl : 0 < l) (k : ℕ) : ∃ x y, x < l ∧ rank2 l x y = k := by
  have hex : ∃ s, k < tri l (s + 1) := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (le_tri hl _)⟩
  set s := Nat.find hex with hs
  have h1 : k < tri l (s + 1) := Nat.find_spec hex
  have h2 : tri l s ≤ k := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0]; simp [tri]
    · have := Nat.find_min hex (show s - 1 < s by omega)
      rw [Nat.sub_add_cancel h0] at this
      omega
  have h3 := tri_succ l s
  refine ⟨tri l (s + 1) - k - 1, s - (tri l (s + 1) - k - 1), by omega, ?_⟩
  have h4 : tri l (s + 1) - k - 1 + (s - (tri l (s + 1) - k - 1)) = s := by omega
  unfold rank2
  rw [h4]
  omega

/-- Telescoping from an occupied column to an empty one, the step that bounds the number of
columns of height at least `c`. -/
theorem column_bound {l : ℕ} {k δ : ℕ → ℕ} (h0 : ∀ x < l, 0 < k x → 1 ≤ δ x)
    (hr : ∀ x, x + 1 < l → k x ≤ k (x + 1) + δ (x + 1))
    (hl : ∀ x, x + 1 < l → k (x + 1) ≤ k x + δ x) {e : ℕ} (he : e < l) (hke : k e = 0)
    {c : ℕ} (hc : 1 ≤ c) (hG : ((Finset.range l).filter fun x => c ≤ k x).Nonempty) :
    ((Finset.range l).filter fun x => c ≤ k x).card + c ≤ ∑ x ∈ Finset.range l, δ x := by
  set G := (Finset.range l).filter fun x => c ≤ k x with hGdef
  have hGcard : G.card ≤ ∑ x ∈ G, δ x := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [hGdef, Finset.mem_filter, Finset.mem_range] at hx
    exact h0 x hx.1 (by omega)
  -- the column of height at least `c` nearest to `e`
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image G (fun x => (x - e) + (e - x)) hG
  have hz' := hz
  rw [hGdef, Finset.mem_filter, Finset.mem_range] at hz'
  have hout : ∀ x, (x - e) + (e - x) < (z - e) + (e - z) → x ∉ G := fun x hx hxG => by
    have := hmin x hxG
    omega
  have hmain : ∀ P : Finset ℕ, Disjoint G P → P ⊆ Finset.range l → k z ≤ ∑ x ∈ P, δ x →
      G.card + c ≤ ∑ x ∈ Finset.range l, δ x := by
    intro P h1 h2 h3
    have h4 : ∑ x ∈ G ∪ P, δ x ≤ ∑ x ∈ Finset.range l, δ x :=
      Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _) h2)
    rw [Finset.sum_union h1] at h4
    omega
  rcases lt_trichotomy z e with h | h | h
  · have key : ∀ j, z + j < l → k z ≤ k (z + j) + ∑ x ∈ Finset.Ioc z (z + j), δ x := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hr (z + j) (by omega)
        rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega)]
        omega
    refine hmain (Finset.Ioc z e) ?_ ?_ ?_
    · refine Finset.disjoint_right.2 fun x hx => hout x ?_
      rw [Finset.mem_Ioc] at hx
      omega
    · intro x hx
      rw [Finset.mem_Ioc] at hx
      exact Finset.mem_range.2 (by omega)
    · have := key (e - z) (by omega)
      rwa [Nat.add_sub_cancel' h.le, hke, zero_add] at this
  · rw [h] at hz'
    omega
  · have key : ∀ j, e + j < l → k (e + j) ≤ k e + ∑ x ∈ Finset.Ico e (e + j), δ x := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hl (e + j) (by omega)
        rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
        omega
    refine hmain (Finset.Ico e z) ?_ ?_ ?_
    · refine Finset.disjoint_right.2 fun x hx => hout x ?_
      rw [Finset.mem_Ico] at hx
      omega
    · intro x hx
      rw [Finset.mem_Ico] at hx
      exact Finset.mem_range.2 (by omega)
    · have := key (z - e) (by omega)
      rwa [Nat.add_sub_cancel' h.le, hke, zero_add] at this

/-- Two points of the strip that differ by one step. -/
def Adj2 (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

section
variable {l : ℕ} {S T : Finset (ℕ × ℕ)}

/-- The layer-cake step for the lower bound on boundaries in the strip. -/
theorem card_le_of_boundary_lt (hS : ∀ p ∈ S, p.1 < l)
    (hT : ∀ p ∈ S, ∀ q : ℕ × ℕ, q.1 < l → Adj2 p q → q ∈ T) (hB : (T \ S).card < l) :
    S.card ≤ ∑ u ∈ Finset.range ((T \ S).card - 1), (u + 1) := by
  classical
  set k : ℕ → ℕ := fun x => (S.filter fun p => p.1 = x).card with hk
  set δ : ℕ → ℕ := fun x => ((T \ S).filter fun p => p.1 = x).card with hδ
  have hsum : ∑ x ∈ Finset.range l, δ x ≤ (T \ S).card := by
    rw [hδ, ← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _)
    · intro x _ y _ hxy
      refine Finset.disjoint_left.2 fun p hp hp' => hxy ?_
      rw [Finset.mem_filter] at hp hp'
      exact hp.2.symm.trans hp'.2
  have h0 : ∀ x < l, 0 < k x → 1 ≤ δ x := by
    intro x hx hpos
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun p : ℕ × ℕ => p.2)
      (Finset.card_pos.1 hpos)
    rw [Finset.mem_filter] at hp
    refine Finset.card_pos.2 ⟨(x, p.2 + 1), ?_⟩
    rw [Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨⟨hT p hp.1 _ hx (Or.inl ⟨hp.2, Or.inl rfl⟩), fun hmem => ?_⟩, rfl⟩
    have := hmax (x, p.2 + 1) (Finset.mem_filter.2 ⟨hmem, rfl⟩)
    simp at this
  -- a neighbouring column is copied into the closed neighbourhood
  have hcopy : ∀ x x', x' < l → (x + 1 = x' ∨ x' + 1 = x) → k x ≤ k x' + δ x' := by
    intro x x' hx' hxx
    calc k x ≤ (S.filter (fun p => p.1 = x') ∪ (T \ S).filter fun p => p.1 = x').card := by
          refine Finset.card_le_card_of_injOn (fun p => (x', p.2)) ?_ ?_
          · intro p hp
            rw [Finset.mem_coe, Finset.mem_filter] at hp
            have hmem : (x', p.2) ∈ T := hT p hp.1 _ hx' (Or.inr ⟨rfl, by simpa [hp.2] using hxx⟩)
            by_cases h : (x', p.2) ∈ S
            · simp [h]
            · simp [h, hmem]
          · intro p hp q hq hpq
            rw [Finset.mem_coe, Finset.mem_filter] at hp hq
            have : p.2 = q.2 := (Prod.mk.inj hpq).2
            exact Prod.ext (hp.2.trans hq.2.symm) this
      _ ≤ _ := Finset.card_union_le _ _
  -- some column is empty
  obtain ⟨e, he, hke⟩ : ∃ e < l, k e = 0 := by
    by_contra hcon
    push Not at hcon
    have : ∑ _x ∈ Finset.range l, 1 ≤ ∑ x ∈ Finset.range l, δ x :=
      Finset.sum_le_sum fun x hx => h0 x (Finset.mem_range.1 hx)
        (Nat.pos_of_ne_zero (hcon x (Finset.mem_range.1 hx)))
    simp at this
    omega
  have hcol : ∀ c, 1 ≤ c → ((Finset.range l).filter fun x => c ≤ k x).Nonempty →
      ((Finset.range l).filter fun x => c ≤ k x).card + c ≤ (T \ S).card := fun c hc hG =>
    (column_bound h0 (fun x hx => hcopy x (x + 1) hx (Or.inl rfl))
      (fun x hx => hcopy (x + 1) x (by omega) (Or.inr rfl)) he hke hc hG).trans hsum
  set B := (T \ S).card with hBdef
  have hkB : ∀ x ∈ Finset.range l,
      k x = ∑ c ∈ Finset.range (B - 1), if c + 1 ≤ k x then 1 else 0 := by
    intro x hx
    rw [Finset.sum_boole]
    have hle : k x ≤ B - 1 := by
      rcases Nat.eq_zero_or_pos (k x) with h | h
      · omega
      · have hne : ((Finset.range l).filter fun y => k x ≤ k y).Nonempty :=
          ⟨x, Finset.mem_filter.2 ⟨hx, le_rfl⟩⟩
        have h1 := hcol (k x) h hne
        have h2 := Finset.card_pos.2 hne
        omega
    have : (Finset.range (B - 1)).filter (fun c => c + 1 ≤ k x) = Finset.range (k x) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this]
    simp
  calc S.card = ∑ x ∈ Finset.range l, k x :=
        Finset.card_eq_sum_card_fiberwise fun p hp =>
          Finset.mem_coe.2 (Finset.mem_range.2 (hS p hp))
    _ = ∑ x ∈ Finset.range l, ∑ c ∈ Finset.range (B - 1), if c + 1 ≤ k x then 1 else 0 :=
        Finset.sum_congr rfl hkB
    _ = ∑ c ∈ Finset.range (B - 1), ((Finset.range l).filter fun x => c + 1 ≤ k x).card := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_boole]; simp
    _ ≤ ∑ c ∈ Finset.range (B - 1), (B - 1 - 1 - c + 1) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [Finset.mem_range] at hc
        rcases Finset.eq_empty_or_nonempty ((Finset.range l).filter fun x => c + 1 ≤ k x) with h | h
        · rw [h]; simp
        · have := hcol (c + 1) (by omega) h
          omega
    _ = ∑ u ∈ Finset.range (B - 1), (u + 1) :=
        Finset.sum_range_reflect (fun u => u + 1) (B - 1)

/-- The bound on boundaries behind `rank2_neighbour_lt`. -/
theorem boundary_ge (hS : ∀ p ∈ S, p.1 < l)
    (hT : ∀ p ∈ S, ∀ q : ℕ × ℕ, q.1 < l → Adj2 p q → q ∈ T) {h : ℕ} (hh : tri l h < S.card) :
    min (h + 2) l ≤ (T \ S).card := by
  by_contra hlt
  have h1 := card_le_of_boundary_lt hS hT (by omega)
  have h2 : ∑ u ∈ Finset.range ((T \ S).card - 1), (u + 1) ≤ tri l h := by
    unfold tri
    calc _ = ∑ u ∈ Finset.range ((T \ S).card - 1), min (u + 1) l :=
          Finset.sum_congr rfl fun u hu => by rw [Finset.mem_range] at hu; omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  omega

/-- The two-dimensional isoperimetric step in the form that the compressions need. -/
theorem rank2_neighbour_lt (hS : ∀ p ∈ S, p.1 < l) (hST : S ⊆ T)
    (hT : ∀ p ∈ S, ∀ q : ℕ × ℕ, q.1 < l → Adj2 p q → q ∈ T) {p q : ℕ × ℕ} (hp : p.1 < l)
    (hq : q.1 < l) (hpq : Adj2 p q) (hr : rank2 l p.1 p.2 < S.card) :
    rank2 l q.1 q.2 < T.card := by
  have h1 := rank2_bounds (y := p.2) hp
  have h2 := rank2_bounds (y := q.2) hq
  have hc := Finset.card_sdiff_add_card_eq_card hST
  have hs : q.1 + q.2 + 1 = p.1 + p.2 ∨ (q.1 + q.2 = p.1 + p.2 + 1 ∧ p.1 ≤ q.1) := by
    unfold Adj2 at hpq
    omega
  rcases hs with h | ⟨h, h'⟩
  · rw [h] at h2
    omega
  · have h3 := boundary_ge hS hT (h := p.1 + p.2) (by omega)
    rw [h] at h2
    have h4 := tri_succ l (p.1 + p.2 + 1)
    omega

end

end SharpClassificationSavingProfilesUnrestricted
