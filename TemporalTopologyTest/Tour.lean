/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import TemporalTopology

/-!
# The train leaves at noon

Up to noon the train stands in the station, and after that it moves. What does it do *at* noon? Is
there a last instant at which it stands? Is there a first instant at which it moves?

There are four possible answers:

![Four ways in which rest can end and motion begin](docs/change.svg)

Each of them is right for some kind of time. The third one is right if time runs in ticks, like a
film with its single pictures. The fourth one needs a time with holes. In time as physics describes
it, only the first two are possible. This library proves such statements, and then asks which of the
two is right for the train.
-/

namespace TemporalTopologyTest.Tour

open TemporalTopology Set Filter Topology

/-!
# The kind of time decides

A time line is a set of instants with an order: of two different instants, one is earlier. Take a
change that happens once and for good. The instants before it form a **cut** `A`: with every instant
all earlier ones belong to `A`, and `A` is neither empty nor everything. `HasLast A` says that the
old state has a last instant, `HasFirst A` that the new state has a first one.

| Time like | Between two instants there are | Last instant before, first instant after |
| --- | --- | --- |
| the integers | finitely many others | both, always |
| the real numbers | infinitely many, without holes | exactly one of the two, always |
| the rational numbers | infinitely many, with holes | never both, sometimes neither |

The first two lines can be turned round: they characterise the kind of time. “Without holes” is
expressed by `PreconnectedSpace`: time cannot be divided into two open parts.
-/

example {T : Type} [LinearOrder T] :
    (∀ a b : T, (Icc a b).Finite) ↔ ∀ A : Set T, IsCut A → HasLast A ∧ HasFirst A :=
  finite_Icc_iff_forall_isCut

example {T : Type} [LinearOrder T] [TopologicalSpace T] [OrderTopology T] :
    PreconnectedSpace T ↔ ∀ A : Set T, IsCut A → Xor (HasLast A) (HasFirst A) :=
  preconnectedSpace_iff_forall_isCut

/-- The hole in the rational numbers is at the square root of 2. All rational numbers are on one
side of it or on the other, and none is next to it. -/
example : ∃ A : Set ℚ, IsCut A ∧ ¬ HasLast A ∧ ¬ HasFirst A := ⟨_, isCut_sqrt_two⟩

/-!
# Rest has a last instant, motion has no first

In real time there is exactly one of the two instants, but which one? The order of time does not
say. For the train there is an answer, because its position changes continuously, without jumps. To
be exactly at the starting place is a **closed** condition: a limit of such positions is again such
a position. Then the last instant belongs to rest.
-/

/-- The position of the train, in kilometres from its starting place. Noon is the instant 0. -/
noncomputable def position (t : ℝ) : ℝ := max 0 t

/-- At noon the train is still at its starting place. It is away from it at each later instant, but
there is no first instant at which it is away. -/
example : position 0 = 0 ∧ (∀ t > 0, position t ≠ 0) ∧
    ¬ ∃ d, IsLeast {t | position t ≠ 0} d := by
  have away : ∀ t, position t ≠ 0 ↔ 0 < t := fun t => by simp [position]
  refine ⟨by simp [position], fun t => (away t).2, ?_⟩
  rintro ⟨d, hd, first⟩
  have hd := (away d).1 hd
  exact absurd (first ((away _).2 (half_pos hd))) (not_le.2 (half_lt_self hd))

/-!
Whatever instant `d` after noon you name, the train was already away from its place at `d / 2`.
There is nothing special about this train. The theorem holds for every continuous history `f` and
every closed state `P`:
-/

example {X : Type} [TopologicalSpace X] {f : ℝ → X} {P : Set X} {s t : ℝ}
    (hf : Continuous f) (hP : IsClosed P) (hst : s ≤ t)
    (hs : f s ∈ P) (ht : f t ∉ P) :
    ∃ c ∈ Ico s t, f c ∈ P ∧ (∀ x ∈ Ioc c t, f x ∉ P) ∧
      ¬ ∃ d, IsLeast {x | c < x ∧ f x ∉ P} d :=
  exists_last_and_no_first hf hP hst hs ht

/-!
At the next station it is the other way round. There is a first instant at which the train is at
its destination (`exists_first_instant`). And if two closed states exclude each other, such as “at
the station” and “at the next station”, there is always a stretch of time in between, when neither
is there (`exists_transition`).

# A lamp that is switched infinitely often

A lamp is switched on. After half a minute it is switched off, after another quarter of a minute on
again, and so on, each time after half the time. When one minute is over, it has been switched
infinitely often. Is it on or off?

![The lamp is on and off in shorter and shorter steps](docs/lamp.svg)

James Thomson asked this in 1954. It cannot be on, he said, because it was never switched on
without being switched off again. It cannot be off for the same reason. So the task is impossible.
Paul Benacerraf replied that the description only speaks about the instants *before* the end, and
so it says nothing about the end.
-/

/-- The instants at which the lamp is switched: 0, 1/2, 3/4, 7/8 and so on. Their limit is 1. -/
noncomputable def switch (n : ℕ) : ℝ := 1 - (1 / 2) ^ n

/-- `IsZeno` says that the instants increase and that 1 is their supremum. -/
theorem isZeno_switch : IsZeno switch 1 := isZeno_halving

/-- The states of the lamp in the library: on after even steps, off after odd ones. -/
example : lamp 0 = true ∧ lamp 1 = false ∧ lamp 2 = true := by decide

/-- Both ends are compatible with everything that happened before. But with neither of them is the
history of the lamp continuous from the left at the end. -/
example : (∀ l : Bool, ∃ f, IsStepHistory switch lamp f ∧ f 1 = l) ∧
    ∀ f, IsStepHistory switch lamp f → ¬ ContinuousWithinAt f (Iic 1) 1 :=
  not_continuousWithinAt_lamp isZeno_switch

/-!
So on this point the theorem agrees with Benacerraf: there is no contradiction. It does not say
whether such a lamp could be built.

# When the end is determined

For the train we took for granted that at noon it is where its earlier positions lead to. That is
continuity. For the lamp there is no such state, because its states do not approach anything. This
is the exact condition. Let a thing have the states `s 0`, `s 1`, `s 2` … in turn. It can end in
the state `l` in a continuous way if and only if these states converge to `l`.
-/

example {X : Type} [TopologicalSpace X] (s : ℕ → X) (l : X) :
    (∃ f, IsStepHistory switch s f ∧ f 1 = l ∧ ContinuousWithinAt f (Iic 1) 1) ↔
      Tendsto s atTop (𝓝 l) :=
  exists_continuous_completion_iff isZeno_switch s l

/-- Now the lamp is not switched but dimmed, to brightness 1, 1/2, 1/3 and so on. Then there is
exactly one continuous end: dark. -/
example (l : ℝ) :
    (∃ f, IsStepHistory switch (fun n => 1 / ((n : ℝ) + 1)) f ∧ f 1 = l ∧
      ContinuousWithinAt f (Iic 1) 1) ↔ l = 0 := by
  rw [exists_continuous_completion_iff isZeno_switch]
  have dark := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact ⟨fun h => tendsto_nhds_unique h dark, fun h => h ▸ dark⟩

/-!
Achilles, who runs after the tortoise, is on the harmless side. Again and again he reaches the place
where the tortoise has just been. These infinitely many instants have a limit too, and at the limit
both are at the same place. Let `v` and `w` be the speeds and `d` the head start.
-/

example {v w d : ℝ} (hw : 0 < w) (hvw : w < v) (hd : 0 < d) {t : ℕ → ℝ}
    (h0 : t 0 = 0) (hstep : ∀ n, v * t (n + 1) = d + w * t n) :
    IsZeno t (d / (v - w)) ∧ v * (d / (v - w)) = d + w * (d / (v - w)) :=
  isZeno_achilles hw hvw hd h0 hstep

/-!
# What makes time real

How much must one say about time until only the real numbers are left? Four things are enough: it
has no beginning and no end, it is connected, and some countable set of instants is dense in it,
so that between any two instants there is one from this set.
-/

example {T : Type} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    [NoMinOrder T] [NoMaxOrder T] [ConnectedSpace T]
    [TopologicalSpace.SeparableSpace T] :
    Nonempty (T ≃o ℝ) :=
  nonempty_orderIso_real

/-!
Mathematics does not tell us whether our time is like that. It tells us what follows if it is. The
puzzle about noon has one answer in ticking time and another in real time.
-/

end TemporalTopologyTest.Tour
