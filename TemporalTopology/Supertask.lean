/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.MonotoneConvergence
public import TemporalTopology.Cut

/-!
# Zeno sequences and supertasks

A *Zeno sequence* for the instant `c` is a strictly increasing sequence of instants with supremum
`c`. A supertask consists of infinitely many steps that are carried out at these instants. The state
of the thing is known at every instant before `c`. What is its state at `c`?

* Without a further condition the state at `c` is not determined by all the earlier states.
  Thomson (1954) argued that a lamp that has been switched infinitely often can be neither on nor
  off at the end, and concluded that such a task cannot be completed. Benacerraf (1962) answered
  that the description of the lamp only covers the instants before the end, so that it is
  compatible with both states.
* If the history is continuous from the left at `c`, and the space of states is Hausdorff, then the
  states at the instants of the sequence determine it.
* A continuous value exists exactly if the states converge. For a lamp that is switched infinitely
  often they do not converge, so no state of the lamp at `c` makes its history continuous from the
  left.

These are statements about functions on the time line. Whether a supertask can be carried out is not
their subject.

## Main results

* `exists_isZeno`, `not_isZeno`: Zeno sequences exist in dense time and not in discrete time.
* `state_undetermined`, `eq_of_continuousWithinAt`: undetermined, and determined by continuity.
* `exists_isStepHistory`: histories that go through given states, with any state at the end.
* `IsStepHistory.continuousWithinAt_iff`: continuity at the end is convergence of the states.
* `not_continuousWithinAt_lamp`: Thomson's lamp.
* `no_first_event`: decreasing sequences of instants, as in the paradoxes of Benardete.
* `isZeno_achilles`: Achilles and the tortoise.

## References

* J. F. Thomson, *Tasks and super-tasks*, Analysis 15 (1954)
* P. Benacerraf, *Tasks, super-tasks, and the modern Eleatics*, The Journal of Philosophy 59 (1962)
* J. A. Benardete, *Infinity: An Essay in Metaphysics*, Clarendon Press, 1964
-/

@[expose] public section

namespace TemporalTopology

open Set Topology Filter

variable {T X : Type*} [LinearOrder T] {t : ℕ → T} {c : T}

/-! ### Zeno sequences -/

/-- A Zeno sequence for `c`: strictly increasing instants with supremum `c`. -/
structure IsZeno (t : ℕ → T) (c : T) : Prop where
  /-- Each instant of the sequence is later than the ones before. -/
  strictMono : StrictMono t
  /-- The instant `c` is the first one that is not before any member of the sequence. -/
  isLUB : IsLUB (range t) c

namespace IsZeno

variable (h : IsZeno t c)
include h

theorem lt (n : ℕ) : t n < c := (h.strictMono (Nat.lt_succ_self n)).trans_le (h.isLUB.1 ⟨_, rfl⟩)

/-- Every instant before `c` is before some member of the sequence. -/
theorem exists_lt {x : T} (hx : x < c) : ∃ n, x < t n := by
  obtain ⟨_, ⟨n, rfl⟩, hn, -⟩ := h.isLUB.exists_between hx
  exact ⟨n, hn⟩

/-- Before `c` the sequence has only finitely many members up to a given instant. -/
theorem finite_le {x : T} (hx : x < c) : {n | t n ≤ x}.Finite := by
  obtain ⟨n, hn⟩ := h.exists_lt hx
  exact (finite_Iio n).subset fun m hm => h.strictMono.lt_iff_lt.1 (hm.trans_lt hn)

/-- Every instant from `t 0` on and before `c` lies in exactly one of the stages. -/
theorem existsUnique_stage {x : T} (h0 : t 0 ≤ x) (hx : x < c) :
    ∃! n, x ∈ Ico (t n) (t (n + 1)) := by
  classical
  have hex : ∃ n, x < t n := h.exists_lt hx
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h1 => (h1 ▸ Nat.find_spec hex).not_ge h0
  refine ⟨m, ⟨not_lt.1 (Nat.find_min hex (by lia)), hm ▸ Nat.find_spec hex⟩, fun k hk => ?_⟩
  have h1 : m + 1 ≤ k + 1 := hm ▸ Nat.find_min' hex hk.2
  have h2 : k < m + 1 := h.strictMono.lt_iff_lt.1 (hk.1.trans_lt (hm ▸ Nat.find_spec hex))
  lia

theorem tendsto [TopologicalSpace T] [OrderTopology T] : Tendsto t atTop (𝓝 c) :=
  tendsto_atTop_isLUB h.strictMono.monotone h.isLUB

/-- The sequence approaches `c` from the left. -/
theorem tendsto_left [TopologicalSpace T] [OrderTopology T] : Tendsto t atTop (𝓝[<] c) :=
  tendsto_nhdsWithin_iff.2 ⟨h.tendsto, .of_forall h.lt⟩

end IsZeno

/-- In the order topology a Zeno sequence is a strictly increasing sequence with limit `c`. -/
theorem isZeno_iff [TopologicalSpace T] [OrderTopology T] :
    IsZeno t c ↔ StrictMono t ∧ Tendsto t atTop (𝓝 c) :=
  ⟨fun h => ⟨h.strictMono, h.tendsto⟩, fun h => ⟨h.1, isLUB_of_tendsto_atTop h.1.monotone h.2⟩⟩

/-- In dense first-countable time every instant that is not the first one has a Zeno sequence. -/
theorem exists_isZeno [TopologicalSpace T] [OrderTopology T] [FirstCountableTopology T]
    [DenselyOrdered T] {a : T} (h : a < c) : ∃ t, IsZeno t c ∧ ∀ n, a < t n := by
  obtain ⟨t, h1, h2, h3⟩ := exists_seq_strictMono_tendsto' h
  exact ⟨t, isZeno_iff.2 ⟨h1, h3⟩, fun n => (h2 n).1⟩

/-- In time with only finitely many instants between any two there are no Zeno sequences. -/
theorem not_isZeno (hfin : ∀ a b : T, (Icc a b).Finite) (t : ℕ → T) (c : T) : ¬ IsZeno t c :=
  fun h => infinite_range_of_injective h.strictMono.injective <| (hfin (t 0) c).subset <| by
    rintro _ ⟨n, rfl⟩
    exact ⟨h.strictMono.monotone n.zero_le, (h.lt n).le⟩

/-- The reversed order: if the instants `t n` strictly decrease to `c`, then none of them is the
first one, although each instant after `c` is preceded by infinitely many of them. This is the order
of the events in the paradoxes of Benardete (1964), where infinitely many obstacles are waiting and
none of them is the first. The theorem is only about this order. It does not say what happens to
the traveller. -/
theorem no_first_event (h : StrictAnti t) (hc : IsGLB (range t) c) :
    (¬ ∃ n, IsLeast (range t) (t n)) ∧ ∀ x > c, {n | t n < x}.Infinite := by
  refine ⟨fun ⟨n, hn⟩ => (hn.2 ⟨n + 1, rfl⟩).not_gt (h (Nat.lt_succ_self n)), fun x hx => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, -, hn⟩ := hc.exists_between hx
  exact (Ici_infinite n).mono fun m hm => (h.antitone hm).trans_lt hn

/-! ### The state at the limit -/

/-- The state at `c` is not determined by the earlier states: for any two states there are histories
that agree at every other instant and have these states at `c`. -/
theorem state_undetermined (f : T → X) (c : T) (x y : X) :
    ∃ g h : T → X, (∀ s, s ≠ c → g s = f s ∧ h s = f s) ∧ g c = x ∧ h c = y := by
  classical
  exact ⟨Function.update f c x, Function.update f c y,
    fun s hs => ⟨Function.update_of_ne hs _ _, Function.update_of_ne hs _ _⟩, by simp, by simp⟩

section Continuity

variable [TopologicalSpace T] [OrderTopology T] [TopologicalSpace X] {f g : T → X}

/-- The state at `c` is determined by the states at the instants of a Zeno sequence, if the
histories are continuous from the left at `c` and the space of states is Hausdorff. -/
theorem eq_of_continuousWithinAt [T2Space X] (h : IsZeno t c)
    (hf : ContinuousWithinAt f (Iic c) c) (hg : ContinuousWithinAt g (Iic c) c)
    (hfg : ∀ n, f (t n) = g (t n)) : f c = g c := by
  have h1 : Tendsto t atTop (𝓝[≤] c) :=
    h.tendsto_left.mono_right (nhdsWithin_mono c Iio_subset_Iic_self)
  refine tendsto_nhds_unique (hf.tendsto.comp h1) ?_
  convert hg.tendsto.comp h1 using 1
  exact funext hfg

/-- In particular two such histories that agree before `c` agree at `c`. -/
theorem eq_of_forall_lt [T2Space X] [FirstCountableTopology T] [DenselyOrdered T] {a : T}
    (ha : a < c) (hf : ContinuousWithinAt f (Iic c) c) (hg : ContinuousWithinAt g (Iic c) c)
    (hfg : ∀ s < c, f s = g s) : f c = g c :=
  let ⟨_, h, _⟩ := exists_isZeno ha
  eq_of_continuousWithinAt h hf hg fun n => hfg _ (h.lt n)

/-! ### Histories in steps -/

omit [TopologicalSpace T] [OrderTopology T] [TopologicalSpace X] in
/-- A history that has the state `s n` from the instant `t n` on and before `t (n + 1)`. If `t` is a
Zeno sequence for `c`, then nothing is said about the instants before `t 0`, about `c`, and about
later instants. -/
def IsStepHistory (t : ℕ → T) (s : ℕ → X) (f : T → X) : Prop :=
  ∀ n, ∀ x ∈ Ico (t n) (t (n + 1)), f x = s n

omit [TopologicalSpace T] [OrderTopology T] [TopologicalSpace X] in
/-- For every sequence of states and every state `l` there is a history that goes through these
states in steps and has the state `l` at the end. -/
theorem exists_isStepHistory (h : IsZeno t c) (s : ℕ → X) (l : X) :
    ∃ f, IsStepHistory t s f ∧ f c = l := by
  classical
  refine ⟨fun x => if hx : t 0 ≤ x ∧ x < c then s (h.existsUnique_stage hx.1 hx.2).choose else l,
    fun n x hx => ?_, by simp⟩
  have h1 : t 0 ≤ x ∧ x < c :=
    ⟨(h.strictMono.monotone n.zero_le).trans hx.1, hx.2.trans (h.lt _)⟩
  simp only [h1, and_self, dite_true]
  rw [(h.existsUnique_stage h1.1 h1.2).unique
    (h.existsUnique_stage h1.1 h1.2).choose_spec.1 hx]

/-- A step history is continuous from the left at the end if and only if the states converge to the
state at the end. -/
theorem IsStepHistory.continuousWithinAt_iff {s : ℕ → X} (h : IsZeno t c)
    (hf : IsStepHistory t s f) :
    ContinuousWithinAt f (Iic c) c ↔ Tendsto s atTop (𝓝 (f c)) := by
  have hft : ∀ n, f (t n) = s n := fun n =>
    hf n _ ⟨le_rfl, h.strictMono (Nat.lt_succ_self n)⟩
  constructor
  · intro hc
    have := hc.tendsto.comp
      (h.tendsto_left.mono_right (nhdsWithin_mono c Iio_subset_Iic_self))
    exact this.congr hft
  · intro hs U hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs hU)
    refine mem_nhdsWithin.2 ⟨Ioi (t N), isOpen_Ioi, h.lt N, fun x ⟨hx1, hx2⟩ => ?_⟩
    rcases (mem_Iic.1 hx2).lt_or_eq with hx | rfl
    · obtain ⟨n, hn, -⟩ :=
        h.existsUnique_stage ((h.strictMono.monotone N.zero_le).trans (le_of_lt hx1)) hx
      have : N < n + 1 := h.strictMono.lt_iff_lt.1 (lt_trans hx1 hn.2)
      rw [mem_preimage, hf n x hn]
      exact hN n (by lia)
    · exact mem_preimage.2 (mem_of_mem_nhds hU)

/-- A supertask with the states `s n` can be completed with the state `l`, so that the history is
continuous from the left at the end, if and only if the states converge to `l`. The history may jump
at the earlier instants `t n`. -/
theorem exists_continuous_completion_iff (h : IsZeno t c) (s : ℕ → X) (l : X) :
    (∃ f, IsStepHistory t s f ∧ f c = l ∧ ContinuousWithinAt f (Iic c) c) ↔
      Tendsto s atTop (𝓝 l) := by
  constructor
  · rintro ⟨f, hf, rfl, hc⟩
    exact (hf.continuousWithinAt_iff h).1 hc
  · intro hs
    obtain ⟨f, hf, rfl⟩ := exists_isStepHistory h s l
    exact ⟨f, hf, rfl, (hf.continuousWithinAt_iff h).2 hs⟩

/-! ### Thomson's lamp -/

omit [TopologicalSpace T] [OrderTopology T] [TopologicalSpace X] in
/-- The states of a lamp that is switched at every step: on after the even steps and off after the
odd ones. So the step `0` switches on a lamp that was off. -/
def lamp (n : ℕ) : Bool := n % 2 = 0

/-- The states of the lamp do not converge. -/
theorem not_tendsto_lamp (l : Bool) : ¬ Tendsto lamp atTop (𝓝 l) := by
  rw [nhds_discrete, tendsto_pure, eventually_atTop]
  rintro ⟨N, hN⟩
  have h1 := hN (2 * N) (by lia)
  have h2 := hN (2 * N + 1) (by lia)
  rw [← h2] at h1
  simp [lamp, Nat.add_mod] at h1

/-- Thomson's lamp: it can be on at the end and it can be off at the end, and in neither case is its
history continuous from the left. -/
theorem not_continuousWithinAt_lamp (h : IsZeno t c) :
    (∀ l : Bool, ∃ f, IsStepHistory t lamp f ∧ f c = l) ∧
      ∀ f, IsStepHistory t lamp f → ¬ ContinuousWithinAt f (Iic c) c :=
  ⟨fun l => exists_isStepHistory h lamp l,
    fun _ hf hc => not_tendsto_lamp _ ((hf.continuousWithinAt_iff h).1 hc)⟩

end Continuity

/-! ### Real time -/

/-- Steps that take half as long as the one before are finished after twice the time of the first
one. -/
theorem isZeno_halving : IsZeno (fun n => 1 - (1 / 2 : ℝ) ^ n) 1 := by
  refine isZeno_iff.2 ⟨fun m n h => ?_, ?_⟩
  · have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h
    linarith
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_sub 1

/-- Achilles and the tortoise. Achilles runs with speed `v`, and the tortoise with speed `w` and the
head start `d`. At `t (n + 1)` Achilles reaches the place where the tortoise was at `t n`. Then the
instants `t n` form a Zeno sequence for `d / (v - w)`, the instant at which both are at the same
place. -/
theorem isZeno_achilles {v w d : ℝ} (hw : 0 < w) (hvw : w < v) (hd : 0 < d) {t : ℕ → ℝ}
    (h0 : t 0 = 0) (hstep : ∀ n, v * t (n + 1) = d + w * t n) :
    IsZeno t (d / (v - w)) ∧ v * (d / (v - w)) = d + w * (d / (v - w)) := by
  have hv : 0 < v := hw.trans hvw
  have hsub : 0 < v - w := sub_pos.2 hvw
  have ht : ∀ n, t n = d / (v - w) - d / (v - w) * (w / v) ^ n := fun n => by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h1 : t (n + 1) = (d + w * t n) / v := by rw [eq_div_iff hv.ne', mul_comm, hstep]
      rw [h1, ih, pow_succ]
      field_simp
      ring
  have hr : w / v < 1 := (div_lt_one hv).2 hvw
  have hr0 : 0 < w / v := div_pos hw hv
  refine ⟨isZeno_iff.2 ⟨fun m n h => ?_, ?_⟩, by field_simp; ring⟩
  · rw [ht, ht]
    have := mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hr0 hr h) (div_pos hd hsub)
    linarith
  · rw [funext ht]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr).const_mul
      (d / (v - w))).const_sub (d / (v - w))

end TemporalTopology
