/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Order.Interval.Set.OrdConnectedLinear
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Changes between complementary states

A time line is a linear order. Suppose that something is in one state until it changes, and in the
opposite state from then on. The instants of the first state form a *cut*: a lower set that is
neither empty nor everything. There are four cases: the first state has a last instant or not, and
the second state has a first instant or not.

In this file a *change* is such a cut: it happens once, and for good. States that come and go are
not cuts, and the statements below do not hold for them; see the tests. For such states in a
continuous history see `TemporalTopology.Change`.

* Both exist exactly if the change happens between two neighbouring instants. In dense time this is
  impossible.
* If every bounded nonempty set of instants has a supremum, then at least one of them exists.
* So in connected time there is always exactly one of them, and this characterises connected time.
* In time where only finitely many instants lie between any two, both always exist, and this
  characterises such time. It is not enough that every instant has neighbours.
* In a countable dense time, such as the rational numbers, some changes have neither.

## Main results

* `denselyOrdered_iff_forall_isCut`: dense time.
* `preconnectedSpace_iff_forall_isCut`: connected time.
* `preconnectedSpace_iff_denselyOrdered_and_isLUB`: connected time is dense and has suprema.
* `finite_Icc_iff_forall_isCut`: discrete time, with finitely many instants between any two.
* `exists_isCut_of_countable`: countable dense time has gaps.

## References

* R. Dedekind, *Stetigkeit und irrationale Zahlen*, Vieweg, 1872
* R. Sorabji, *Time, Creation and the Continuum*, Duckworth, 1983
-/

@[expose] public section

namespace TemporalTopology

open Set

variable {T : Type*} [LinearOrder T] {A : Set T} {a b c : T}

/-- The instants of a state that is there at first and then ends for ever: a lower set that is
neither empty nor everything. The complement is the opposite state. -/
structure IsCut (A : Set T) : Prop where
  /-- With an instant it contains all earlier ones. -/
  isLowerSet : IsLowerSet A
  /-- The first state is there at some time. -/
  nonempty : A.Nonempty
  /-- The second state is there at some time. -/
  compl_nonempty : Aᶜ.Nonempty

/-- The state `A` has a last instant. -/
def HasLast (A : Set T) : Prop := ∃ a, IsGreatest A a

/-- The opposite state of `A` has a first instant. -/
def HasFirst (A : Set T) : Prop := ∃ b, IsLeast Aᶜ b

namespace IsCut

variable (hA : IsCut A)
include hA

/-- The first state is earlier than the second one. -/
theorem lt (ha : a ∈ A) (hb : b ∉ A) : a < b := lt_of_not_ge fun h => hb (hA.isLowerSet h ha)

theorem eq_Iic (ha : IsGreatest A a) : A = Iic a :=
  Subset.antisymm (fun _ h => ha.2 h) fun _ h => hA.isLowerSet h ha.1

theorem eq_Iio (hb : IsLeast Aᶜ b) : A = Iio b := by
  ext x
  refine ⟨fun hx => hA.lt hx hb.1, fun hx => ?_⟩
  by_contra h
  exact (hb.2 h).not_gt hx

/-- A last instant of the first state and a first instant of the second one are neighbours. -/
theorem covBy (ha : IsGreatest A a) (hb : IsLeast Aᶜ b) : a ⋖ b := by
  refine ⟨hA.lt ha.1 hb.1, fun c hac hcb => ?_⟩
  rw [hA.eq_Iio hb] at ha
  exact (ha.2 hcb).not_gt hac

/-- Both the last and the first instant exist exactly if the change happens between two neighbouring
instants. -/
theorem hasLast_and_hasFirst_iff : HasLast A ∧ HasFirst A ↔ ∃ a b, a ⋖ b ∧ A = Iic a := by
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨a, b, hA.covBy ha hb, hA.eq_Iic ha⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨⟨a, isGreatest_Iic⟩, b, notMem_Iic.2 hab.lt, fun c hc => hab.ge_of_gt (not_le.1 hc)⟩

/-- The instants of the first state have a supremum exactly if one of the two boundary instants
exists. -/
theorem exists_isLUB_iff : (∃ c, IsLUB A c) ↔ HasLast A ∨ HasFirst A := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases h : c ∈ A
    · exact .inl ⟨c, h, hc.1⟩
    · exact .inr ⟨c, h, fun x hx => hc.2 fun y hy => (hA.lt hy hx).le⟩
  · intro h
    by_cases h' : HasLast A
    · exact h'.imp fun _ h => h.isLUB
    · obtain ⟨b, hb⟩ := h.resolve_left h'
      refine ⟨b, fun x hx => (hA.lt hx hb.1).le, fun c hc => ?_⟩
      by_contra! h1
      exact h' ⟨c, by rw [hA.eq_Iio hb]; exact h1, hc⟩

end IsCut

theorem isCut_Iic (h : a < b) : IsCut (Iic a) := ⟨IsLowerSet.Iic a, nonempty_Iic, b, notMem_Iic.2 h⟩

theorem isCut_Iio (h : a < b) : IsCut (Iio b) := ⟨IsLowerSet.Iio b, ⟨a, h⟩, b, notMem_Iio.2 le_rfl⟩

/-! ### Dense time -/

/-- Time is dense if and only if no change has both a last instant of the first state and a first
instant of the second one. -/
theorem denselyOrdered_iff_forall_isCut :
    DenselyOrdered T ↔ ∀ A : Set T, IsCut A → ¬ (HasLast A ∧ HasFirst A) := by
  rw [denselyOrdered_iff_forall_not_covBy]
  constructor
  · rintro h A hA ⟨⟨a, ha⟩, b, hb⟩
    exact h a b (hA.covBy ha hb)
  · intro h a b hab
    exact h _ (isCut_Iic hab.lt) ((isCut_Iic hab.lt).hasLast_and_hasFirst_iff.2 ⟨a, b, hab, rfl⟩)

/-! ### Complete and connected time -/

/-- Every change has a boundary instant on one side or the other if and only if every bounded
nonempty set of instants has a supremum. -/
theorem forall_isLUB_iff_forall_isCut :
    (∀ S : Set T, S.Nonempty → BddAbove S → ∃ c, IsLUB S c) ↔
      ∀ A : Set T, IsCut A → HasLast A ∨ HasFirst A := by
  constructor
  · intro h A hA
    obtain ⟨b, hb⟩ := hA.compl_nonempty
    exact hA.exists_isLUB_iff.1 (h A hA.nonempty ⟨b, fun a ha => (hA.lt ha hb).le⟩)
  · intro h S hne ⟨u, hu⟩
    -- The instants up to some member of `S` have the same upper bounds as `S`.
    have hub : upperBounds (lowerClosure S : Set T) = upperBounds S := upperBounds_lowerClosure
    by_cases huS : u ∈ S
    · exact ⟨u, hu, fun v hv => hv huS⟩
    · have hA : IsCut (lowerClosure S : Set T) := by
        refine ⟨(lowerClosure S).lower, hne.mono subset_lowerClosure, u, ?_⟩
        rintro ⟨s, hs, hus⟩
        exact huS (le_antisymm hus (hu hs) ▸ hs)
      obtain ⟨c, hc⟩ := hA.exists_isLUB_iff.2 (h _ hA)
      exact ⟨c, by rwa [IsLUB, hub] at hc⟩

section Topology

variable [TopologicalSpace T] [OrderTopology T]

/-- In connected time every change that happens once and for good has either a last instant of the
first state or a first instant of the second one, but not both. -/
theorem IsCut.xor [PreconnectedSpace T] (hA : IsCut A) : Xor (HasLast A) (HasFirst A) := by
  -- With both or none of the two instants the first state would be open and closed.
  have hne : ¬ IsClopen A := fun h => by
    rcases isClopen_iff.1 h with rfl | rfl
    · exact not_nonempty_empty hA.nonempty
    · exact hA.compl_nonempty.ne_empty compl_univ
  by_cases h1 : HasLast A <;> by_cases h2 : HasFirst A
  · obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    refine absurd ⟨?_, ?_⟩ hne
    · rw [hA.eq_Iic ha]; exact isClosed_Iic
    · rw [hA.eq_Iio hb]; exact isOpen_Iio
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h2, h1⟩
  · refine absurd ⟨⟨?_⟩, ?_⟩ hne
    · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      obtain ⟨y, hy, hyx⟩ : ∃ y ∈ Aᶜ, y < x := by
        by_contra! h; exact h2 ⟨x, hx, h⟩
      exact Filter.mem_of_superset (Ioi_mem_nhds hyx) fun z hz h =>
        hy (hA.isLowerSet (le_of_lt hz) h)
    · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      obtain ⟨y, hy, hxy⟩ : ∃ y ∈ A, x < y := by
        by_contra! h; exact h1 ⟨x, hx, h⟩
      exact Filter.mem_of_superset (Iio_mem_nhds hxy) fun z hz => hA.isLowerSet (le_of_lt hz) hy

/-- Time is connected if and only if every change between complementary states that happens once and
for good has exactly one of the two boundary instants: a last instant of the first state or a first
instant of the second one. -/
theorem preconnectedSpace_iff_forall_isCut :
    PreconnectedSpace T ↔ ∀ A : Set T, IsCut A → Xor (HasLast A) (HasFirst A) := by
  refine ⟨fun _ _ hA => hA.xor, fun h => ?_⟩
  refine preconnectedSpace_iff_clopen.2 fun U hU => ?_
  by_contra! hcon
  -- Let `u ∈ U` and `v ∉ U`. By symmetry assume `u < v`.
  obtain ⟨V, hV, u, v, hu, hv, huv⟩ : ∃ V : Set T, IsClopen V ∧ ∃ u v, u ∈ V ∧ v ∉ V ∧ u < v := by
    obtain ⟨u, hu⟩ := hcon.1
    obtain ⟨v, hv⟩ := (ne_univ_iff_exists_notMem U).1 hcon.2
    rcases lt_trichotomy u v with h | rfl | h
    · exact ⟨U, hU, u, v, hu, hv, h⟩
    · exact absurd hu hv
    · exact ⟨Uᶜ, hU.compl, v, u, hv, fun h => h hu, h⟩
  -- Consider the instants before `V` is first left after `u`.
  let A : Set T := {x | ∀ y, u ≤ y → y ≤ x → y ∈ V}
  have huA : u ∈ A := fun y h1 h2 => le_antisymm h2 h1 ▸ hu
  have hA : IsCut A :=
    ⟨fun x y hyx hx z h1 h2 => hx z h1 (h2.trans hyx), ⟨u, huA⟩, v, fun h => hv (h v huv.le le_rfl)⟩
  rcases h A hA with ⟨⟨a, ha⟩, hno⟩ | ⟨⟨b, hb⟩, hno⟩
  · -- The last instant `a` is in the open set `V`, so there would be a neighbour after it.
    have hua : u ≤ a := ha.2 huA
    have haV : a ∈ V := ha.1 a hua le_rfl
    obtain ⟨b, hab, hsub⟩ := exists_Ico_subset_of_mem_nhds (hV.isOpen.mem_nhds haV)
      ⟨v, hA.lt ha.1 fun h => hv (h v huv.le le_rfl)⟩
    have hgap : ∀ x, a < x → b ≤ x := fun x hax => by
      by_contra! hxb
      have hxA : x ∈ A := fun y h1 h2 => by
        rcases le_total y a with h3 | h3
        · exact ha.1 y h1 h3
        · exact hsub ⟨h3, h2.trans_lt hxb⟩
      exact (ha.2 hxA).not_gt hax
    exact hno ⟨b, fun hbA => (ha.2 hbA).not_gt hab,
      fun x hx => hgap x (lt_of_not_ge fun h => hx (hA.isLowerSet h ha.1))⟩
  · -- The first instant `b` is not in the closed set `V`, so there would be a neighbour before it.
    have hub : u < b := hA.lt huA hb.1
    have hbefore : ∀ y, u ≤ y → y < b → y ∈ V := fun y h1 h2 => by
      have : y ∈ A := by rw [hA.eq_Iio hb]; exact h2
      exact this y h1 le_rfl
    have hbV : b ∈ Vᶜ := fun hbV => hb.1 fun y h1 h2 =>
      h2.lt_or_eq.elim (hbefore y h1) fun h => h ▸ hbV
    obtain ⟨c, hcb, hsub⟩ :=
      exists_Ioc_subset_of_mem_nhds (hV.compl.isOpen.mem_nhds hbV) ⟨u, hub⟩
    refine hno ⟨max c u, by rw [hA.eq_Iio hb]; exact max_lt hcb hub, fun x hx => ?_⟩
    by_contra! hlt
    rw [hA.eq_Iio hb] at hx
    have h1 := max_lt_iff.1 hlt
    exact hsub ⟨h1.1, le_of_lt hx⟩ (hbefore x h1.2.le hx)

/-- Time is connected if and only if it is dense and every bounded nonempty set of instants has a
supremum. -/
theorem preconnectedSpace_iff_denselyOrdered_and_isLUB :
    PreconnectedSpace T ↔
      DenselyOrdered T ∧ ∀ S : Set T, S.Nonempty → BddAbove S → ∃ c, IsLUB S c := by
  rw [preconnectedSpace_iff_forall_isCut, denselyOrdered_iff_forall_isCut,
    forall_isLUB_iff_forall_isCut, ← forall_and]
  refine forall_congr' fun A => ?_
  rw [← imp_and]
  exact imp_congr_right fun _ => by rw [xor_iff_or_and_not_and, and_comm]

end Topology

/-! ### Discrete time -/

/-- There are only finitely many instants between any two if and only if every change has both a
last instant of the first state and a first instant of the second one. -/
theorem finite_Icc_iff_forall_isCut :
    (∀ a b : T, (Icc a b).Finite) ↔ ∀ A : Set T, IsCut A → HasLast A ∧ HasFirst A := by
  constructor
  · intro h A hA
    obtain ⟨a, ha⟩ := hA.nonempty
    obtain ⟨b, hb⟩ := hA.compl_nonempty
    have hab := hA.lt ha hb
    constructor
    · obtain ⟨m, hm⟩ := ((h a b).inter_of_left A).exists_maximal ⟨a, ⟨le_rfl, hab.le⟩, ha⟩
      refine ⟨m, hm.prop.2, fun x hx => ?_⟩
      by_contra! hmx
      exact (hm.le_of_ge ⟨⟨hm.prop.1.1.trans hmx.le, (hA.lt hx hb).le⟩, hx⟩ hmx.le).not_gt hmx
    · obtain ⟨m, hm⟩ := ((h a b).inter_of_left Aᶜ).exists_minimal ⟨b, ⟨hab.le, le_rfl⟩, hb⟩
      refine ⟨m, hm.prop.2, fun x hx => ?_⟩
      by_contra! hmx
      exact (hm.le_of_le ⟨⟨(hA.lt ha hx).le, hmx.le.trans hm.prop.1.2⟩, hx⟩ hmx.le).not_gt hmx
  · intro h a b
    by_contra hinf
    have hab : a ≤ b := by
      by_contra! h'
      exact hinf (by rw [Icc_eq_empty h'.not_ge]; exact finite_empty)
    -- The instants that are reached from `a` in finitely many steps.
    have hA : IsCut {x | (Icc a x).Finite} :=
      ⟨fun x y hyx hx => hx.subset (Icc_subset_Icc_right hyx), ⟨a, by simp⟩, b, hinf⟩
    obtain ⟨⟨m, hm⟩, n, hn⟩ := h _ hA
    have hmn := hA.covBy hm hn
    refine hn.1 ((hm.1.insert n).subset fun x hx => ?_)
    rcases hx.2.lt_or_eq with h1 | h1
    · exact .inr ⟨hx.1, hmn.le_of_lt h1⟩
    · exact .inl h1

/-! ### Gaps -/

/-- In the rational numbers the change at the square root of two has neither a last nor a first
instant. -/
theorem isCut_sqrt_two :
    IsCut {x : ℚ | x < 0 ∨ x ^ 2 < 2} ∧ ¬ HasLast {x : ℚ | x < 0 ∨ x ^ 2 < 2} ∧
      ¬ HasFirst {x : ℚ | x < 0 ∨ x ^ 2 < 2} := by
  have hne : ∀ x : ℚ, x ^ 2 ≠ 2 := fun x hx => by
    have h1 : IsSquare (2 : ℚ) := ⟨x, by rw [← hx, sq]⟩
    rw [Rat.isSquare_iff] at h1
    obtain ⟨⟨n, hn⟩, -⟩ := h1
    have h2 : ((2 : ℚ).num) = 2 := rfl
    rw [h2] at hn
    have h3 : n.natAbs * n.natAbs = 2 := by rw [← Int.natAbs_mul, ← hn]; rfl
    have h4 : n.natAbs < 2 := by nlinarith
    interval_cases n.natAbs <;> omega
  refine ⟨⟨?_, ⟨0, by norm_num⟩, 2, by norm_num⟩, ?_, ?_⟩
  · rintro x y hyx (hx | hx)
    · exact .inl (hyx.trans_lt hx)
    · rcases lt_or_ge y 0 with hy | hy
      · exact .inl hy
      · exact .inr (by nlinarith)
  · -- A larger element is `(2 x + 2) / (x + 2)`.
    rintro ⟨x, hx, hmax⟩
    have h0 : 0 ≤ x := hmax (.inr (by norm_num))
    have hx2 : x ^ 2 < 2 := hx.resolve_left h0.not_gt
    have h2 : (2 * x + 2) / (x + 2) ∈ {x : ℚ | x < 0 ∨ x ^ 2 < 2} := by
      right
      rw [div_pow, div_lt_iff₀ (by positivity)]
      nlinarith
    have h3 := hmax h2
    rw [div_le_iff₀ (by positivity)] at h3
    nlinarith
  · rintro ⟨x, hx, hmin⟩
    have hx' : 0 ≤ x ∧ 2 ≤ x ^ 2 := by
      simpa only [mem_compl_iff, mem_ofPred_eq, not_or, not_lt] using hx
    have hx2 : 2 < x ^ 2 := lt_of_le_of_ne hx'.2 (hne x).symm
    have h2 : (2 * x + 2) / (x + 2) ∈ {x : ℚ | x < 0 ∨ x ^ 2 < 2}ᶜ := by
      have h0 := hx'.1
      simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_lt]
      refine ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    have h3 := hmin h2
    have h0 := hx'.1
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith

/-- In a countable dense time line with more than one instant there is a change with neither a last
instant of the first state nor a first instant of the second one. By Cantor's theorem each open
interval has the order of the rational numbers. -/
theorem exists_isCut_of_countable [Countable T] [DenselyOrdered T] [Nontrivial T] :
    ∃ A : Set T, IsCut A ∧ ¬ HasLast A ∧ ¬ HasFirst A := by
  obtain ⟨a, b, hab⟩ := exists_pair_lt T
  have : Nonempty (Ioo a b) := (exists_between hab).elim fun c hc => ⟨⟨c, hc⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense (Ioo a b) ℚ
  obtain ⟨hQ, hl, hf⟩ := isCut_sqrt_two
  generalize {x : ℚ | x < 0 ∨ x ^ 2 < 2} = Q at hQ hl hf
  -- Transport the gap of the rational numbers.
  have hmem : ∀ y : Ioo a b, (∃ z : Ioo a b, (y : T) ≤ z ∧ e z ∈ Q) ↔ e y ∈ Q := fun y =>
    ⟨fun ⟨z, h1, h2⟩ => hQ.isLowerSet (e.monotone h1) h2, fun h => ⟨y, le_rfl, h⟩⟩
  have hbA : ¬ ∃ z : Ioo a b, b ≤ z ∧ e z ∈ Q := fun ⟨z, h, _⟩ => h.not_gt z.2.2
  refine ⟨{x | ∃ z : Ioo a b, x ≤ z ∧ e z ∈ Q},
    ⟨fun x y hyx ⟨z, h1, h2⟩ => ⟨z, hyx.trans h1, h2⟩, ?_, b, hbA⟩, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hQ.nonempty
    exact ⟨e.symm q, e.symm q, le_rfl, by simpa using hq⟩
  · rintro ⟨m, ⟨z, h1, h2⟩, hmax⟩
    refine hl ⟨e z, h2, fun q hq => ?_⟩
    have h3 : ((e.symm q : Ioo a b) : T) ≤ m := hmax ⟨e.symm q, le_rfl, by simpa using hq⟩
    exact e.symm_apply_le.1 (h3.trans h1)
  · rintro ⟨m, hm, hmin⟩
    obtain ⟨q, hq⟩ := hQ.compl_nonempty
    have hout : ∀ q ∉ Q, m ≤ (e.symm q : Ioo a b) := fun q hq =>
      hmin fun h => hq (by simpa using (hmem _).1 h)
    have hma : a < m := by
      by_contra! h
      obtain ⟨p, hp⟩ := hQ.nonempty
      exact hm ⟨e.symm p, h.trans (e.symm p).2.1.le, by simpa using hp⟩
    have hmb : m < b := (hout q hq).trans_lt (e.symm q).2.2
    refine hf ⟨e ⟨m, hma, hmb⟩, fun h => hm ((hmem ⟨m, hma, hmb⟩).2 h), fun q hq => ?_⟩
    exact e.le_symm_apply.1 (show (⟨m, hma, hmb⟩ : Ioo a b) ≤ e.symm q from hout q hq)

end TemporalTopology
