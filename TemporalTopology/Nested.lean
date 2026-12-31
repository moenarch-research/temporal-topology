/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Order.PartialSups
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Order.MonotoneConvergence
public import TemporalTopology.Cut

/-!
# Instants as limits of nested intervals

Let `a` be an increasing and `b` a decreasing sequence of instants with `a n ≤ b n`. Then the closed
intervals from `a n` to `b n` are nested. They have exactly the instant `c` in common if and only if
both sequences converge to `c`.

In complete time nested closed intervals always have an instant in common. In countable dense time
there are nested closed intervals without a common instant. So there not every sequence of nested
intervals belongs to an instant.

## Main results

* `iInter_Icc_eq_singleton_iff`, `iInter_Icc_eq_singleton_iff_tendsto`
* `iInter_Icc_nonempty`, `exists_iInter_Icc_eq_empty`
* `exists_nested_intervals`: in dense first-countable time every instant that is neither the first
  nor the last one is the limit of nested intervals of positive length.

## References

* A. N. Whitehead, *The Concept of Nature*, Cambridge University Press, 1920 (instants as limits of
  nested durations)
-/

@[expose] public section

namespace TemporalTopology

open Set Topology Filter

variable {T : Type*} [LinearOrder T] {a b : ℕ → T} {c : T}

/-- The intervals from `a n` to `b n` are nested. -/
structure IsNested (a b : ℕ → T) : Prop where
  /-- The beginnings increase. -/
  monotone : Monotone a
  /-- The ends decrease. -/
  antitone : Antitone b
  /-- No interval is empty. -/
  le : ∀ n, a n ≤ b n

namespace IsNested

variable (h : IsNested a b)
include h

/-- Every beginning is before every end. -/
theorem le_of (m n : ℕ) : a m ≤ b n :=
  (h.monotone (le_max_left m n)).trans ((h.le _).trans (h.antitone (le_max_right m n)))

theorem Icc_antitone : Antitone fun n => Icc (a n) (b n) :=
  fun _ _ hmn => Icc_subset_Icc (h.monotone hmn) (h.antitone hmn)

end IsNested

theorem mem_iInter_Icc_iff {x : T} :
    x ∈ ⋂ n, Icc (a n) (b n) ↔ x ∈ upperBounds (range a) ∧ x ∈ lowerBounds (range b) := by
  simp [upperBounds, lowerBounds, forall_and]

/-- The intervals from `a n` to `b n` have exactly the instant `c` in common if and only if `c` is
the supremum of the beginnings and the infimum of the ends. They need not be nested for this. -/
theorem iInter_Icc_eq_singleton_iff :
    ⋂ n, Icc (a n) (b n) = {c} ↔ IsLUB (range a) c ∧ IsGLB (range b) c := by
  constructor
  · intro hc
    have hmem : ∀ x, x ∈ ⋂ n, Icc (a n) (b n) ↔ x = c := fun x => by rw [hc, mem_singleton_iff]
    simp only [mem_iInter_Icc_iff] at hmem
    obtain ⟨h1, h2⟩ := (hmem c).2 rfl
    refine ⟨⟨h1, fun u hu => ?_⟩, h2, fun u hu => ?_⟩
    · by_contra! hlt
      exact hlt.ne ((hmem u).1 ⟨hu, fun y hy => hlt.le.trans (h2 hy)⟩)
    · by_contra! hlt
      exact hlt.ne' ((hmem u).1 ⟨fun y hy => (h1 hy).trans hlt.le, hu⟩)
  · rintro ⟨h1, h2⟩
    ext x
    rw [mem_iInter_Icc_iff, mem_singleton_iff]
    refine ⟨fun hx => le_antisymm (h2.2 hx.2) (h1.2 hx.1), ?_⟩
    rintro rfl
    exact ⟨h1.1, h2.1⟩

/-- Nested intervals have exactly the instant `c` in common if and only if the beginnings and the
ends converge to `c`. -/
theorem iInter_Icc_eq_singleton_iff_tendsto [TopologicalSpace T] [OrderTopology T]
    (h : IsNested a b) :
    ⋂ n, Icc (a n) (b n) = {c} ↔ Tendsto a atTop (𝓝 c) ∧ Tendsto b atTop (𝓝 c) := by
  rw [iInter_Icc_eq_singleton_iff]
  exact ⟨fun hc => ⟨tendsto_atTop_isLUB h.monotone hc.1, tendsto_atTop_isGLB h.antitone hc.2⟩,
    fun hc => ⟨isLUB_of_tendsto_atTop h.monotone hc.1, isGLB_of_tendsto_atTop h.antitone hc.2⟩⟩

/-- If every bounded nonempty set of instants has a supremum, then nested closed intervals have an
instant in common. -/
theorem iInter_Icc_nonempty (hsup : ∀ S : Set T, S.Nonempty → BddAbove S → ∃ c, IsLUB S c)
    (h : IsNested a b) : (⋂ n, Icc (a n) (b n)).Nonempty := by
  obtain ⟨c, hc⟩ := hsup (range a) (range_nonempty a) ⟨b 0, by rintro _ ⟨n, rfl⟩; exact h.le_of n 0⟩
  refine ⟨c, mem_iInter_Icc_iff.2 ⟨hc.1, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact hc.2 (by rintro _ ⟨m, rfl⟩; exact h.le_of m n)

/-- In countable time a change without a boundary instant gives nested closed intervals without a
common instant. -/
theorem exists_iInter_Icc_eq_empty_of_isCut [Countable T] {A : Set T} (hA : IsCut A)
    (hl : ¬ HasLast A) (hf : ¬ HasFirst A) :
    ∃ a b : ℕ → T, IsNested a b ∧ ⋂ n, Icc (a n) (b n) = ∅ := by
  -- Take the running maxima of `A` and the running minima of the complement.
  have key : ∀ {S : Type _} [LinearOrder S] [Countable S] (B : Set S), B.Nonempty →
      (¬ ∃ m, IsGreatest B m) →
        ∃ u : ℕ → S, Monotone u ∧ (∀ n, u n ∈ B) ∧ ∀ x ∈ B, ∃ n, x < u n := by
    intro S _ _ B hB hno
    have : Nonempty B := hB.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat B
    have hmem : ∀ n, partialSups (fun n => (e n : S)) n ∈ B := fun n => by
      rw [partialSups_eq_sup'_range]
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := n))
        fun n => (e n : S)
      rw [hi]
      exact (e i).2
    refine ⟨_, (partialSups fun n => (e n : S)).monotone, hmem, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ B, x < y := by
      by_contra! h; exact hno ⟨x, hx, h⟩
    obtain ⟨n, hn⟩ := he ⟨y, hy⟩
    refine ⟨n, hxy.trans_le ?_⟩
    have h1 : (e n : S) ≤ partialSups (fun n => (e n : S)) n :=
      le_partialSups (fun n => (e n : S)) n
    rwa [hn] at h1
  obtain ⟨a, ha, haA, ha'⟩ := key A hA.nonempty hl
  have : Countable Tᵒᵈ := inferInstanceAs (Countable T)
  obtain ⟨b, hb, hbA, hb'⟩ := key (S := Tᵒᵈ) (OrderDual.ofDual ⁻¹' Aᶜ) hA.compl_nonempty hf
  refine ⟨a, fun n => OrderDual.ofDual (b n),
    ⟨ha, fun _ _ h => hb h, fun n => (hA.lt (haA n) (hbA n)).le⟩, ?_⟩
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rw [mem_iInter_Icc_iff] at hx
  by_cases hxA : x ∈ A
  · obtain ⟨n, hn⟩ := ha' x hxA
    exact (hx.1 ⟨n, rfl⟩).not_gt hn
  · obtain ⟨n, hn⟩ := hb' (OrderDual.toDual x) hxA
    exact (hx.2 ⟨n, rfl⟩).not_gt hn

/-- In countable dense time with more than one instant there are nested closed intervals without a
common instant. -/
theorem exists_iInter_Icc_eq_empty [Countable T] [DenselyOrdered T] [Nontrivial T] :
    ∃ a b : ℕ → T, IsNested a b ∧ ⋂ n, Icc (a n) (b n) = ∅ :=
  let ⟨_, hA, hl, hf⟩ := exists_isCut_of_countable (T := T)
  exists_iInter_Icc_eq_empty_of_isCut hA hl hf

/-- In dense first-countable time every instant that is neither the first nor the last one is the
only common instant of nested intervals which all begin before it and end after it. -/
theorem exists_nested_intervals [TopologicalSpace T] [OrderTopology T] [FirstCountableTopology T]
    [DenselyOrdered T] {x y : T} (hx : x < c) (hy : c < y) :
    ∃ a b : ℕ → T, IsNested a b ∧ (∀ n, a n < c ∧ c < b n) ∧ ⋂ n, Icc (a n) (b n) = {c} := by
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_seq_strictMono_tendsto' hx
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_seq_strictAnti_tendsto' hy
  have h : IsNested a b :=
    ⟨ha1.monotone, hb1.antitone, fun n => ((ha2 n).2.trans (hb2 n).1).le⟩
  exact ⟨a, b, h, fun n => ⟨(ha2 n).2, (hb2 n).1⟩,
    (iInter_Icc_eq_singleton_iff_tendsto h).2 ⟨ha3, hb3⟩⟩

end TemporalTopology
