/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.LeftRightNhds
public import TemporalTopology.Cut

/-!
# States and continuous change

The history of a thing is a function `f : T → X` from the time line to a space of states. This file
collects what continuity of the history implies for the instants at which states begin and end.

* If a closed state is given up, then it has a last instant before that. After an earlier instant an
  open state has no first instant.
* A continuous history does not jump between disjoint closed states: between them there is an
  interval of intermediate stages.
* If the states are discrete, then a continuous history on connected time never changes.

Closed and open refer to the space of states. This is the reason for the asymmetry between starting
and stopping. Take the position as the state. To be at a given place is a closed state, and to be
away from it is an open one. So a body that leaves a place has a last instant at the place and no
first instant away from it, and a body that arrives has a first instant at the place and no last
instant away from it. The same holds for speed zero and nonzero speed if the speed is continuous.
If the speed jumps, then these results say nothing about the speed at the instant of the jump.

The results on closed states hold on every time line whose closed intervals are compact, and the
results on open states hold on every dense one. The real numbers are both. In discrete time the
interval of transition can be empty.

## Main results

* `exists_last_instant`, `exists_first_instant`: boundary instants of closed states.
* `not_isLeast_of_isOpen`, `not_isGreatest_of_isOpen`: open states have none.
* `exists_last_and_no_first`: a closed state is given up with a last instant, and without a first
  instant of its absence.
* `exists_transition`: the interval of transition between two disjoint closed states.
* `exists_intermediate`: between two disjoint closed states of a connected history there is a stage
  that belongs to neither.
* `exists_nhds_boundary`: every change on connected time has an instant in the boundary.

## References

* R. Sorabji, *Time, Creation and the Continuum*, Duckworth, 1983
* C. L. Hamblin, *Starting and stopping*, The Monist 53 (1969)
-/

@[expose] public section

namespace TemporalTopology

open Set Topology

variable {T X : Type*} [LinearOrder T] [TopologicalSpace T] [OrderTopology T] [TopologicalSpace X]
  {f : T → X} {P Q : Set X} {s t : T}

/-! ### Boundary instants of closed and open states -/

section Closed

variable [CompactIccSpace T]

/-- If a closed state is there at `s` and not at the later instant `t`, then there is a last instant
of the state before `t`. This needs a closed state: an open one can end without a last instant.
The state may have been interrupted before, and it may come back after `t`. -/
theorem exists_last_instant (hf : Continuous f) (hP : IsClosed P) (hst : s ≤ t) (hs : f s ∈ P)
    (ht : f t ∉ P) : ∃ c ∈ Ico s t, f c ∈ P ∧ ∀ x ∈ Ioc c t, f x ∉ P := by
  obtain ⟨c, hc⟩ := (isCompact_Icc.inter_right (hP.preimage hf)).exists_isGreatest
    (s := Icc s t ∩ f ⁻¹' P) ⟨s, ⟨le_rfl, hst⟩, hs⟩
  refine ⟨c, ⟨hc.1.1.1, lt_of_le_of_ne hc.1.1.2 ?_⟩, hc.1.2, fun x hx hxP => ?_⟩
  · rintro rfl; exact ht hc.1.2
  · exact (hc.2 ⟨⟨hc.1.1.1.trans hx.1.le, hx.2⟩, hxP⟩).not_gt hx.1

/-- If a closed state is there at `t` and not at the earlier instant `s`, then there is a first
instant of the state after `s`. -/
theorem exists_first_instant (hf : Continuous f) (hP : IsClosed P) (hst : s ≤ t) (hs : f s ∉ P)
    (ht : f t ∈ P) : ∃ c ∈ Ioc s t, f c ∈ P ∧ ∀ x ∈ Ico s c, f x ∉ P := by
  obtain ⟨c, hc⟩ := (isCompact_Icc.inter_right (hP.preimage hf)).exists_isLeast
    (s := Icc s t ∩ f ⁻¹' P) ⟨t, ⟨hst, le_rfl⟩, ht⟩
  refine ⟨c, ⟨lt_of_le_of_ne hc.1.1.1 ?_, hc.1.1.2⟩, hc.1.2, fun x hx hxP => ?_⟩
  · rintro rfl; exact hs hc.1.2
  · exact (hc.2 ⟨⟨hx.1, hx.2.le.trans hc.1.1.2⟩, hxP⟩).not_gt hx.2

/-- Between two disjoint closed states a continuous history has an interval of transition: a last
instant `c` of the first state and a first instant `d` of the second one after it, with neither
state in between. If time is dense, then there are instants in between. -/
theorem exists_transition (hf : Continuous f) (hP : IsClosed P) (hQ : IsClosed Q)
    (hPQ : Disjoint P Q) (hst : s ≤ t) (hs : f s ∈ P) (ht : f t ∈ Q) :
    ∃ c d, s ≤ c ∧ c < d ∧ d ≤ t ∧ f c ∈ P ∧ f d ∈ Q ∧ ∀ x ∈ Ioo c d, f x ∉ P ∪ Q := by
  obtain ⟨d, hd, hdQ, hd'⟩ :=
    exists_first_instant hf hQ hst (disjoint_left.1 hPQ hs) ht
  obtain ⟨c, hc, hcP, hc'⟩ :=
    exists_last_instant hf hP hd.1.le hs (disjoint_right.1 hPQ hdQ)
  refine ⟨c, d, hc.1, hc.2, hd.2, hcP, hdQ, fun x hx h => ?_⟩
  exact h.elim (hc' x ⟨hx.1, hx.2.le⟩) (hd' x ⟨hc.1.trans hx.1.le, hx.2⟩)

end Closed

section Open

variable [DenselyOrdered T]

/-- In dense time an open state never has a first instant after an instant `s`. -/
theorem not_isLeast_of_isOpen (hf : Continuous f) (hP : IsOpen P) (s t : T) :
    ¬ IsLeast (f ⁻¹' P ∩ Ioi s) t := by
  rintro ⟨⟨htP, hst⟩, hmin⟩
  obtain ⟨c, hc, hsub⟩ := exists_Ioc_subset_of_mem_nhds' ((hP.preimage hf).mem_nhds htP) hst
  obtain ⟨x, hx⟩ := exists_between hc.2
  exact (hmin ⟨hsub ⟨hx.1, hx.2.le⟩, hc.1.trans_lt hx.1⟩).not_gt hx.2

/-- In dense time an open state never has a last instant before an instant `t`. -/
theorem not_isGreatest_of_isOpen (hf : Continuous f) (hP : IsOpen P) (s t : T) :
    ¬ IsGreatest (f ⁻¹' P ∩ Iio t) s := by
  rintro ⟨⟨hsP, hst⟩, hmax⟩
  obtain ⟨c, hc, hsub⟩ := exists_Ico_subset_of_mem_nhds' ((hP.preimage hf).mem_nhds hsP) hst
  obtain ⟨x, hx⟩ := exists_between hc.1
  exact (hmax ⟨hsub ⟨hx.1.le, hx.2⟩, hx.2.trans_le hc.2⟩).not_gt hx.1

/-- The start of motion: if the state `P` is closed, and is given up between `s` and `t`, then there
is a last instant of `P` before `t`, but no first instant after it at which `P` is absent. For the
start of a motion let `P` be the state of being at the starting place. -/
theorem exists_last_and_no_first [CompactIccSpace T] (hf : Continuous f) (hP : IsClosed P)
    (hst : s ≤ t) (hs : f s ∈ P) (ht : f t ∉ P) :
    ∃ c ∈ Ico s t, f c ∈ P ∧ (∀ x ∈ Ioc c t, f x ∉ P) ∧
      ¬ ∃ d, IsLeast {x | c < x ∧ f x ∉ P} d := by
  obtain ⟨c, hc, hcP, hc'⟩ := exists_last_instant hf hP hst hs ht
  refine ⟨c, hc, hcP, hc', fun ⟨d, hd⟩ => ?_⟩
  refine not_isLeast_of_isOpen hf hP.isOpen_compl c d ?_
  convert hd using 1
  ext x
  exact and_comm

end Open

/-! ### Intermediate stages -/

omit [LinearOrder T] [OrderTopology T] in
/-- A continuous history on connected time that has the states `P` and `Q` at some instants, both
closed and never there together, also has an instant at which neither is there. -/
theorem exists_intermediate [PreconnectedSpace T] (hf : Continuous f) (hP : IsClosed P)
    (hQ : IsClosed Q) (hPQ : Disjoint P Q) (hs : f s ∈ P) (ht : f t ∈ Q) :
    ∃ x, f x ∉ P ∪ Q := by
  by_contra! h
  have h1 : IsClopen (f ⁻¹' P) := by
    refine ⟨hP.preimage hf, ?_⟩
    have : f ⁻¹' P = (f ⁻¹' Q)ᶜ := by
      ext x
      exact ⟨fun hx => disjoint_left.1 hPQ hx, fun hx => (h x).resolve_right hx⟩
    rw [this]
    exact (hQ.preimage hf).isOpen_compl
  rcases isClopen_iff.1 h1 with h2 | h2
  · exact (h2 ▸ hs : s ∈ (∅ : Set T))
  · exact disjoint_right.1 hPQ ht (h2 ▸ mem_univ t : t ∈ f ⁻¹' P)

omit [LinearOrder T] [OrderTopology T] in
/-- On connected time a continuous history with discrete states never changes. In particular there
is no continuous change between two closed states that exclude each other and leave nothing between
them. If only one of the two is closed, then the change can be continuous. -/
theorem eq_of_discrete [PreconnectedSpace T] [DiscreteTopology X] (hf : Continuous f) (s t : T) :
    f s = f t := hf.isConst_of_preconnectedSpace s t

omit [LinearOrder T] [OrderTopology T] in
/-- If a set of instants on connected time is neither empty nor everything, then there is an instant
in its boundary: every neighbourhood of it has instants with and without the state. -/
theorem exists_nhds_boundary [PreconnectedSpace T] {A : Set T} (hs : s ∈ A) (ht : t ∉ A) :
    ∃ c, ∀ U ∈ 𝓝 c, (U ∩ A).Nonempty ∧ (U ∩ Aᶜ).Nonempty := by
  obtain ⟨c, hc⟩ := nonempty_frontier_iff.2 ⟨⟨s, hs⟩, fun h => ht (h ▸ mem_univ t)⟩
  rw [frontier_eq_closure_inter_closure] at hc
  exact ⟨c, fun U hU => ⟨mem_closure_iff_nhds.1 hc.1 U hU, mem_closure_iff_nhds.1 hc.2 U hU⟩⟩

end TemporalTopology
