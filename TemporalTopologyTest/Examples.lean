/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import TemporalTopology

/-! Worked examples. -/

namespace TemporalTopologyTest

open TemporalTopology Set Filter Topology

/-! ### The instant of change -/

/-- Real time: a light is on up to the instant `0` and off after it. There is a last instant with
light, and no first instant without it. -/
example : HasLast (Iic (0 : ℝ)) ∧ ¬ HasFirst (Iic (0 : ℝ)) := by
  have h := (isCut_Iic (show (0 : ℝ) < 1 by norm_num)).xor
  have h1 : HasLast (Iic (0 : ℝ)) := ⟨0, isGreatest_Iic⟩
  exact ⟨h1, fun h2 => h.elim (fun h => h.2 h2) fun h => h.2 h1⟩

/-- If it is on only before `0`, then there is a first instant without light and no last instant
with light. -/
example : ¬ HasLast (Iio (0 : ℝ)) ∧ HasFirst (Iio (0 : ℝ)) := by
  have h := (isCut_Iio (show (-1 : ℝ) < 0 by norm_num)).xor
  have h1 : HasFirst (Iio (0 : ℝ)) := ⟨0, by simp, fun x hx => not_lt.1 hx⟩
  exact ⟨fun h2 => h.elim (fun h => h.2 h1) fun h => h.2 h2, h1⟩

/-- In time with the order of the integers every change has both instants. -/
example (A : Set ℤ) (hA : IsCut A) : HasLast A ∧ HasFirst A :=
  finite_Icc_iff_forall_isCut.1 finite_Icc A hA

/-- In time with the order of the rational numbers a change can have neither. -/
example : ∃ A : Set ℚ, IsCut A ∧ ¬ HasLast A ∧ ¬ HasFirst A := ⟨_, isCut_sqrt_two⟩

/-! ### Continuous change -/

/-- The position of a body that is at rest up to the instant `0` and then moves. -/
noncomputable def position (t : ℝ) : ℝ := max 0 t

/-- It has a last instant of rest and no first instant of motion. -/
example : IsGreatest {t | position t = 0} 0 ∧ ¬ ∃ d, IsLeast {t | position t ≠ 0} d := by
  have h : ∀ t, position t = 0 ↔ t ≤ 0 := fun t => max_eq_left_iff
  refine ⟨⟨by simp [position], fun t ht => (h t).1 ht⟩, ?_⟩
  simp only [ne_eq, h, not_le]
  rintro ⟨d, hd, hmin⟩
  have hd' : (0 : ℝ) < d := hd
  have h2 : d ≤ d / 2 := hmin (half_pos hd')
  linarith

/-- The same from the general theorem, for every continuous motion. -/
example (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 ≠ 0) :
    ∃ c ∈ Ico (0 : ℝ) 1, f c = 0 ∧ (∀ x ∈ Ioc c 1, f x ≠ 0) ∧
      ¬ ∃ d, IsLeast {x | c < x ∧ f x ≠ 0} d :=
  exists_last_and_no_first hf (isClosed_singleton (x := (0 : ℝ))) zero_le_one h0 h1

/-- Water that is heated from below `0` to above `100` degrees passes through an interval of
temperatures between them. -/
example (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = -5) (h1 : f 1 = 105) :
    ∃ c d, 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧ f c ≤ 0 ∧ 100 ≤ f d ∧ ∀ x ∈ Ioo c d, 0 < f x ∧ f x < 100 := by
  obtain ⟨c, d, h⟩ := exists_transition hf (isClosed_Iic (a := (0 : ℝ)))
    (isClosed_Ici (a := (100 : ℝ))) (disjoint_left.2 fun x hx hx' => by
      have h1 : x ≤ 0 := hx
      have h2 : 100 ≤ x := hx'
      linarith) zero_le_one (show f 0 ≤ 0 by rw [h0]; norm_num)
    (show 100 ≤ f 1 by rw [h1]; norm_num)
  refine ⟨c, d, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun x hx => ?_⟩
  simpa using h.2.2.2.2.2 x hx

/-- No continuous history on real time switches a lamp on. -/
example (f : ℝ → Bool) (hf : Continuous f) (h : f 0 = false) : f 1 = false :=
  (eq_of_discrete hf 1 0).trans h

/-! ### Supertasks -/

/-- Thomson's lamp, switched after 1/2, 3/4, 7/8 … minutes. -/
example : (∀ l : Bool, ∃ f, IsStepHistory (fun n => 1 - (1 / 2 : ℝ) ^ n) lamp f ∧ f 1 = l) ∧
    ∀ f, IsStepHistory (fun n => 1 - (1 / 2 : ℝ) ^ n) lamp f →
      ¬ ContinuousWithinAt f (Iic 1) 1 := not_continuousWithinAt_lamp isZeno_halving

/-- If the brightness of the lamp decreases to zero, then there is exactly one continuous end. -/
example (l : ℝ) :
    (∃ f, IsStepHistory (fun n => 1 - (1 / 2 : ℝ) ^ n) (fun n => 1 / ((n : ℝ) + 1)) f ∧
    f 1 = l ∧ ContinuousWithinAt f (Iic 1) 1) ↔ l = 0 := by
  rw [exists_continuous_completion_iff isZeno_halving]
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact ⟨fun h' => tendsto_nhds_unique h' h, fun h' => h' ▸ h⟩

/-- Achilles runs 10 metres in a second and the tortoise 1 metre, with a head start of 9 metres.
They meet after one second, at 10 metres. -/
example (t : ℕ → ℝ) (h0 : t 0 = 0) (h : ∀ n, 10 * t (n + 1) = 9 + 1 * t n) : IsZeno t 1 := by
  have := (isZeno_achilles one_pos (by norm_num : (1 : ℝ) < 10) (by norm_num : (0 : ℝ) < 9) h0 h).1
  norm_num at this
  exact this

/-- Walls at the distances 1, 1/2, 1/4 …: each point after `0` has walls before it, and no wall is
the first one. -/
example : ¬ ∃ n, IsLeast (range fun n : ℕ => (1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) :=
  (no_first_event (pow_right_strictAnti₀ (by norm_num) (by norm_num))
    (isGLB_of_tendsto_atTop (pow_right_strictAnti₀ (by norm_num) (by norm_num)).antitone
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))).1

/-! ### Nested intervals and order types -/

/-- The instant `0` as the limit of intervals of length 2, 1, 1/2 … -/
example : ⋂ n : ℕ, Icc (-(1 / 2 : ℝ) ^ n) ((1 / 2) ^ n) = {0} := by
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ha : Antitone fun n : ℕ => (1 / 2 : ℝ) ^ n := pow_right_anti₀ (by norm_num) (by norm_num)
  have hnest : IsNested (fun n : ℕ => -(1 / 2 : ℝ) ^ n) fun n => (1 / 2) ^ n :=
    ⟨fun _ _ h => neg_le_neg (ha h), ha, fun n =>
      (neg_nonpos.2 (by positivity)).trans (by positivity)⟩
  exact (iInter_Icc_eq_singleton_iff_tendsto hnest).2 ⟨by simpa using h.neg, h⟩

/-- In rational time some nested intervals have no instant in common. -/
example : ∃ a b : ℕ → ℚ, IsNested a b ∧ ⋂ n, Icc (a n) (b n) = ∅ := exists_iInter_Icc_eq_empty

/-- The rational numbers between `0` and `1` have the order type of all rational numbers. -/
example : Nonempty (Ioo (0 : ℚ) 1 ≃o ℚ) :=
  have : Nonempty (Ioo (0 : ℚ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  nonempty_orderIso_rat

/-- The open interval from `0` to `1` has the order type of the real line. -/
example : Nonempty (Ioo (0 : ℝ) 1 ≃o ℝ) :=
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Ioo one_pos)
  nonempty_orderIso_real

end TemporalTopologyTest
