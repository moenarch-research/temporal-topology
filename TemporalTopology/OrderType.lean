/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.OrderClosed
public import TemporalTopology.Cut

/-!
# Order types of time

In dense time no instant has a next one, and there are infinitely many instants between any two. In
time where only finitely many instants lie between any two, every instant that is not the last one
has a next one. A time line with more than one instant cannot be of both kinds.

Two order types are determined by few properties. A countable dense time line without a first and a
last instant is isomorphic to the rational numbers (Cantor, in Mathlib). A connected separable time
line without a first and a last instant is isomorphic to the real numbers.

## Main results

* `infinite_Ioo`, `exists_covBy_of_finite_Icc`, `subsingleton_of_denselyOrdered_of_finite_Icc`
* `nonempty_orderIso_rat`: the order type of the rational numbers.
* `nonempty_orderIso_real`: the order type of the real numbers.

## References

* G. Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre*, Mathematische Annalen 46
  (1895)
* J. G. Rosenstein, *Linear Orderings*, Academic Press, 1982
-/

@[expose] public section

namespace TemporalTopology

open Set

variable {T : Type*} [LinearOrder T] {a b c : T}

/-! ### Dense and discrete time -/

/-- In dense time there are infinitely many instants between any two. -/
theorem infinite_Ioo [DenselyOrdered T] (h : a < b) : (Ioo a b).Infinite := Ioo_infinite h

/-- If only finitely many instants lie between any two, then each instant with a later one has a
next one. -/
theorem exists_covBy_of_finite_Icc (hfin : ∀ a b : T, (Icc a b).Finite) (h : a < b) :
    ∃ c, a ⋖ c ∧ c ≤ b := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := finite_Icc_iff_forall_isCut.1 hfin _ (isCut_Iic h)
  obtain rfl : m = a := hm.unique isGreatest_Iic
  exact ⟨n, (isCut_Iic h).covBy hm hn, hn.2 (notMem_Iic.2 h)⟩

/-- A time line that is dense, and has only finitely many instants between any two, has at most one
instant. -/
theorem subsingleton_of_denselyOrdered_of_finite_Icc [DenselyOrdered T]
    (hfin : ∀ a b : T, (Icc a b).Finite) : Subsingleton T := by
  by_contra h
  rw [not_subsingleton_iff_nontrivial] at h
  obtain ⟨a, b, hab⟩ := exists_pair_lt T
  exact Icc_infinite hab (hfin a b)

/-! ### The rational numbers -/

/-- Cantor's theorem: a countable dense time line without a first and a last instant has the order
type of the rational numbers. -/
theorem nonempty_orderIso_rat [Countable T] [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T]
    [Nonempty T] : Nonempty (T ≃o ℚ) := Order.iso_of_countable_dense T ℚ

/-! ### The real numbers -/

/-- A connected separable time line without a first and a last instant has the order type of the
real numbers. -/
theorem nonempty_orderIso_real [TopologicalSpace T] [OrderTopology T] [ConnectedSpace T]
    [TopologicalSpace.SeparableSpace T] [NoMinOrder T] [NoMaxOrder T] : Nonempty (T ≃o ℝ) := by
  obtain ⟨hdense, hsup⟩ := preconnectedSpace_iff_denselyOrdered_and_isLUB.1
    (inferInstance : PreconnectedSpace T)
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense T
  -- The countable dense set `D` has the order type of the rational numbers.
  have : Countable D := hDc.to_subtype
  have : Nonempty D := hD.nonempty.to_subtype
  have : DenselyOrdered D := ⟨fun x y hxy => by
    obtain ⟨z, hz, h⟩ := hD.exists_between (show (x : T) < y from hxy)
    exact ⟨⟨z, hz⟩, h.1, h.2⟩⟩
  have hlt : ∀ x : T, ∃ d : D, (d : T) < x := fun x => by
    obtain ⟨y, hy⟩ := exists_lt x
    obtain ⟨z, hz, h⟩ := hD.exists_between hy
    exact ⟨⟨z, hz⟩, h.2⟩
  have hgt : ∀ x : T, ∃ d : D, x < (d : T) := fun x => by
    obtain ⟨y, hy⟩ := exists_gt x
    obtain ⟨z, hz, h⟩ := hD.exists_between hy
    exact ⟨⟨z, hz⟩, h.1⟩
  have : NoMinOrder D := ⟨fun x => hlt x⟩
  have : NoMaxOrder D := ⟨fun x => hgt x⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense D ℚ
  -- Take `x` to the supremum of the rational numbers that belong to earlier members of `D`.
  let U : T → Set ℝ := fun x => (fun d : D => (e d : ℝ)) '' {d | (d : T) < x}
  have hUb : ∀ {x} {d : D}, x ≤ (d : T) → (e d : ℝ) ∈ upperBounds (U x) := by
    rintro x d hd _ ⟨d', hd', rfl⟩
    exact Rat.cast_le.2 (e.monotone (show (d' : T) ≤ d from (lt_of_lt_of_le hd' hd).le))
  have hex : ∀ x, ∃ r, IsLUB (U x) r := fun x => by
    obtain ⟨d, hd⟩ := hlt x
    obtain ⟨d', hd'⟩ := hgt x
    exact Real.exists_isLUB ⟨_, d, hd, rfl⟩ ⟨_, hUb hd'.le⟩
  choose f hf using hex
  have hmono : StrictMono f := fun x y hxy => by
    obtain ⟨d, hd, h1⟩ := hD.exists_between hxy
    obtain ⟨d', hd', h2⟩ := hD.exists_between h1.2
    calc f x ≤ (e ⟨d, hd⟩ : ℝ) := (hf x).2 (hUb h1.1.le)
      _ < (e ⟨d', hd'⟩ : ℝ) := by
        exact_mod_cast e.strictMono (show (⟨d, hd⟩ : D) < ⟨d', hd'⟩ from h2.1)
      _ ≤ f y := (hf y).1 ⟨⟨d', hd'⟩, h2.2, rfl⟩
  have hsurj : Function.Surjective f := fun r => by
    -- The preimage of `r` is the supremum of the members of `D` with values below `r`.
    obtain ⟨p, hp⟩ := exists_rat_lt r
    obtain ⟨q, hq⟩ := exists_rat_gt r
    have hbound : ∀ q : ℚ, r ≤ q → ((e.symm q : D) : T) ∈
        upperBounds ((fun d : D => (d : T)) '' {d | (e d : ℝ) < r}) := by
      rintro q hq _ ⟨d, hd, rfl⟩
      have : e d ≤ q := by exact_mod_cast (lt_of_lt_of_le hd hq).le
      exact (e.le_symm_apply.2 this : d ≤ e.symm q)
    obtain ⟨x, hx⟩ := hsup ((fun d : D => (d : T)) '' {d | (e d : ℝ) < r})
      ⟨_, e.symm p, by simpa using hp, rfl⟩ ⟨_, hbound q hq.le⟩
    refine ⟨x, le_antisymm ((hf x).2 ?_) (le_of_forall_rat_lt_imp_le ?_)⟩
    · rintro _ ⟨d, hd, rfl⟩
      by_contra! h
      exact (hx.2 (by simpa using hbound (e d) h.le)).not_gt hd
    · intro q hq
      obtain ⟨q', h1, h2⟩ := exists_rat_btwn hq
      have h3 : ((e.symm q : D) : T) < e.symm q' := e.symm.strictMono (by exact_mod_cast h1)
      have h4 : ((e.symm q' : D) : T) ≤ x := hx.1 ⟨e.symm q', by simpa using h2, rfl⟩
      simpa using (hf x).1 ⟨e.symm q, h3.trans_le h4, rfl⟩
  exact ⟨hmono.orderIsoOfSurjective f hsurj⟩

end TemporalTopology
