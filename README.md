# temporal-topology

[![CI](https://github.com/moenarch-research/temporal-topology/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/temporal-topology/actions/workflows/ci.yml)

Change, limits and instants on ordered time lines, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/temporal-topology/)** · [all definitions and theorems](https://moenarch-research.github.io/temporal-topology/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`TemporalTopology.Cut`](TemporalTopology/Cut.lean) | a change from a state to the opposite one, once and for good: when the first state has a last instant and when the second one has a first instant; dense, connected and discrete time; gaps in countable dense time |
| [`TemporalTopology.OrderType`](TemporalTopology/OrderType.lean) | dense and discrete time; the order types of the rational and of the real numbers |
| [`TemporalTopology.Change`](TemporalTopology/Change.lean) | continuous histories: why closed states have last and first instants and open states do not; intervals of transition, intermediate stages |
| [`TemporalTopology.Supertask`](TemporalTopology/Supertask.lean) | Zeno sequences; the state at the limit is not determined by the earlier states, but it is under continuity in a Hausdorff space; Thomson’s lamp; events without a first one; Achilles and the tortoise |
| [`TemporalTopology.Nested`](TemporalTopology/Nested.lean) | instants as limits of nested intervals |

For example:

```lean
theorem preconnectedSpace_iff_forall_isCut :
    PreconnectedSpace T ↔ ∀ A : Set T, IsCut A → Xor (HasLast A) (HasFirst A)

theorem finite_Icc_iff_forall_isCut :
    (∀ a b : T, (Icc a b).Finite) ↔ ∀ A : Set T, IsCut A → HasLast A ∧ HasFirst A

theorem exists_continuous_completion_iff (h : IsZeno t c) (s : ℕ → X) (l : X) :
    (∃ f, IsStepHistory t s f ∧ f c = l ∧ ContinuousWithinAt f (Iic c) c) ↔
      Tendsto s atTop (𝓝 l)
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "TemporalTopology"
git = "https://github.com/moenarch-research/temporal-topology"
rev = "v0.1.0"
```

Then `import TemporalTopology`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

A time line is any linear order, with the order topology where a topology is needed. The real, the rational and the integer numbers are the examples in the tests. A state is a set of instants or a value in a space of states, and a history is a function from the time line to that space.

The module `Cut` is about a change that happens once: a state that is there up to some point and never again. States that come and go need not have the boundary instants that its theorems give. The module `Change` allows such states, but it needs a continuous history, and states that are closed or open.

The theorems say what follows from the order and the topology of time. They do not say which order time has, or whether a real process is continuous. For Thomson’s lamp, `not_continuousWithinAt_lamp` says that both states at the end are compatible with all earlier ones, and that none of them makes the history continuous from the left. It does not say whether such a task can be carried out. In the same way `no_first_event` is about the order of the events in Benardete’s paradoxes, and not about what they cause.

Cantor’s theorem on countable dense orders is taken from Mathlib. The theorem on the order type of the real numbers assumes a connected and separable time line without a first and a last instant.

Not covered: relativistic time, branching time, interval orders and other logics of intervals, and histories that are only measurable.

## Related work

* Mathlib has most of the tools: connected orders, suprema, Cantor’s theorem on countable dense orders, and the completion of an order by its cuts in `Mathlib.Order.Completion`. This library adds statements about changes and their boundary instants.
* [julia3claude](https://github.com/irreducible-mystery/julia3claude) has a collection of paradoxes in Lean 4 without Mathlib. It treats Thomson’s lamp by partial sums that alternate between 0 and 1. There is no time line and no state at the end.
* [qbd-portal](https://github.com/braiddynamics/qbd-portal) proves that infinitely many steps do not fit into a bounded interval of real time if each of them takes at least a fixed time. Here the steps become shorter and shorter.
* [formal-logos](https://github.com/moritzbrantner/formal-logos), by the author of this library, has models of supertasks in its part on causation: stages numbered by the natural numbers, with one limit stage after them.

We searched GitHub for Lean projects on supertasks, Thomson’s lamp, the paradoxes of Zeno and Benardete, and the topology of time, and found no other library about them.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests show for the main hypotheses, such as density, connectedness and the Hausdorff property, what fails without them.

## References

* R. Dedekind, *Stetigkeit und irrationale Zahlen*, Vieweg, 1872
* G. Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre*, Mathematische Annalen 46 (1895)
* J. G. Rosenstein, *Linear Orderings*, Academic Press, 1982
* J. F. Thomson, *Tasks and super-tasks*, Analysis 15 (1954)
* P. Benacerraf, *Tasks, super-tasks, and the modern Eleatics*, The Journal of Philosophy 59 (1962)
* J. A. Benardete, *Infinity: An Essay in Metaphysics*, Clarendon Press, 1964
* C. L. Hamblin, *Starting and stopping*, The Monist 53 (1969)
* R. Sorabji, *Time, Creation and the Continuum*, Duckworth, 1983
* A. N. Whitehead, *The Concept of Nature*, Cambridge University Press, 1920

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
