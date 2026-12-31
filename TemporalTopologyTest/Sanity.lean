/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Mathlib.NumberTheory.Real.Irrational
import TemporalTopology

/-! Every definition has instances and counterexamples, and the hypotheses of the main theorems are
satisfiable and needed. -/

namespace TemporalTopologyTest.Sanity

open TemporalTopology Set Filter Topology

/-! ### Cuts -/

example : IsCut (Iic (0 : ℤ)) := isCut_Iic one_pos

example : ¬ IsCut (∅ : Set ℝ) := fun h => not_nonempty_empty h.nonempty

example : ¬ IsCut (univ : Set ℝ) := fun h => by simpa using h.compl_nonempty

example : ¬ IsCut ({0} : Set ℝ) := fun h => by
  have : (-1 : ℝ) ∈ ({0} : Set ℝ) := h.isLowerSet (by norm_num : (-1 : ℝ) ≤ 0) rfl
  norm_num at this

/-- States that come and go can have both a last instant and a first instant of absence, also in
real time. So `IsCut` is needed for `IsCut.xor`. -/
example : HasLast (Iio (0 : ℝ) ∪ Ioc 0 1) ∧ HasFirst (Iio (0 : ℝ) ∪ Ioc 0 1) := by
  refine ⟨⟨1, .inr ⟨one_pos, le_rfl⟩, ?_⟩, 0, by simp, fun x hx => ?_⟩
  · rintro x (hx | hx)
    exacts [hx.le.trans zero_le_one, hx.2]
  · by_contra! h
    exact hx (.inl h)

/-- They can also have neither of them: a state that is there exactly at the rational instants. -/
example : ¬ HasLast (range ((↑) : ℚ → ℝ)) ∧ ¬ HasFirst (range ((↑) : ℚ → ℝ)) := by
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, h⟩
    have : ((q + 1 : ℚ) : ℝ) ≤ q := h ⟨q + 1, rfl⟩
    push_cast at this
    linarith
  · rintro ⟨b, hb, h⟩
    have : b ≤ b - 1 := h (show Irrational (b - 1) by simpa using Irrational.sub_natCast hb 1)
    linarith

/-- An order in which every instant has neighbours, but not only finitely many instants lie between
any two: the natural numbers, followed by the natural numbers in reverse. The change between both
parts has no boundary instant. So neighbours are not enough in `finite_Icc_iff_forall_isCut`. -/
example : ∃ A : Set (ℕ ⊕ₗ ℕᵒᵈ), IsCut A ∧ ¬ HasLast A ∧ ¬ HasFirst A := by
  refine ⟨range fun n => toLex (.inl n), ⟨?_, ⟨_, 0, rfl⟩, toLex (.inr (OrderDual.toDual 0)), ?_⟩,
    ?_, ?_⟩
  · rintro _ y hy ⟨n, rfl⟩
    cases y using Lex.rec with | _ y
    cases y with
    | inl m => exact ⟨m, rfl⟩
    | inr m => exact absurd hy Sum.Lex.not_inr_le_inl
  · rintro ⟨n, hn⟩
    exact absurd (toLex_inj.1 hn) (by simp)
  · rintro ⟨_, ⟨n, rfl⟩, h⟩
    exact absurd (Sum.Lex.inl_le_inl_iff.1 (h ⟨n + 1, rfl⟩)) (by simp)
  · rintro ⟨y, hy, h⟩
    cases y using Lex.rec with | _ y
    cases y with
    | inl m => exact hy ⟨m, rfl⟩
    | inr m =>
      have h1 : toLex (.inr (OrderDual.toDual (OrderDual.ofDual m + 1))) ∉
          range fun n : ℕ => (toLex (.inl n) : ℕ ⊕ₗ ℕᵒᵈ) := by
        rintro ⟨n, hn⟩
        exact absurd (toLex_inj.1 hn) (by simp)
      have h2 : m ≤ OrderDual.toDual (OrderDual.ofDual m + 1) := Sum.Lex.inr_le_inr_iff.1 (h h1)
      have h3 : OrderDual.ofDual m + 1 ≤ OrderDual.ofDual m := h2
      lia

/-- The real numbers without `0`: this time line has a gap, and it does not have the order type of
the real line. So connectedness is needed in `nonempty_orderIso_real`. -/
example : ¬ Nonempty ({x : ℝ // x ≠ 0} ≃o ℝ) := fun ⟨e⟩ => by
  have h : ∀ S : Set {x : ℝ // x ≠ 0}, S.Nonempty → BddAbove S → ∃ c, IsLUB S c := fun S h1 h2 =>
    ⟨e.symm (sSup (e '' S)), e.isLUB_image.1
      (isLUB_csSup (h1.image e) (e.monotone.map_bddAbove h2))⟩
  have hA : IsCut {x : {x : ℝ // x ≠ 0} | (x : ℝ) < 0} :=
    ⟨fun x y hyx hx => lt_of_le_of_lt (show (y : ℝ) ≤ x from hyx) hx, ⟨⟨-1, by norm_num⟩, by simp⟩,
      ⟨1, by norm_num⟩, by simp⟩
  rcases forall_isLUB_iff_forall_isCut.1 h _ hA with ⟨x, hx, hmax⟩ | ⟨x, hx, hmin⟩
  · have hx' : (x : ℝ) < 0 := hx
    have h1 : (x : ℝ) / 2 ≤ x :=
      hmax (a := ⟨x / 2, by simpa using x.2⟩) (show (x : ℝ) / 2 < 0 by linarith)
    linarith
  · have hx' : (0 : ℝ) < x := (not_lt.1 hx).lt_of_ne' x.2
    have h1 : (x : ℝ) ≤ x / 2 :=
      hmin (a := ⟨x / 2, by simpa using x.2⟩) (not_lt.2 (half_pos hx').le)
    linarith

/-- With one instant there is no change, so all statements about changes are trivially true. -/
example (A : Set Unit) : ¬ IsCut A := fun h =>
  let ⟨_, ha⟩ := h.nonempty
  let ⟨_, hb⟩ := h.compl_nonempty
  hb ha

/-- The integers are not connected in their order topology, because their changes have two boundary
instants. -/
example : ¬ PreconnectedSpace ℤ := fun h => by
  have h1 := finite_Icc_iff_forall_isCut.1 (fun a b : ℤ => finite_Icc a b) _ (isCut_Iic one_pos)
  exact (preconnectedSpace_iff_forall_isCut.1 h _ (isCut_Iic one_pos)).elim
    (fun h => h.2 h1.2) fun h => h.2 h1.1

/-- The rational numbers are not connected, because some changes have none. -/
example : ¬ PreconnectedSpace ℚ := fun h => by
  obtain ⟨hA, hl, hf⟩ := isCut_sqrt_two
  exact (preconnectedSpace_iff_forall_isCut.1 h _ hA).elim (fun h => hl h.1) fun h => hf h.1

/-- The real numbers have the properties that characterise connected time. -/
example : DenselyOrdered ℝ ∧ ∀ S : Set ℝ, S.Nonempty → BddAbove S → ∃ c, IsLUB S c :=
  preconnectedSpace_iff_denselyOrdered_and_isLUB.1 inferInstance

/-- The rational numbers are dense, but there is a bounded set without a supremum. -/
example : ¬ ∀ S : Set ℚ, S.Nonempty → BddAbove S → ∃ c, IsLUB S c := fun h => by
  obtain ⟨hA, hl, hf⟩ := isCut_sqrt_two
  exact (forall_isLUB_iff_forall_isCut.1 h _ hA).elim hl hf

/-- In real time there are infinitely many instants between two different ones, so the condition of
discrete time fails. -/
example : ¬ ∀ a b : ℝ, (Icc a b).Finite := fun h => by
  have := subsingleton_of_denselyOrdered_of_finite_Icc h
  exact zero_ne_one (Subsingleton.elim (0 : ℝ) 1)

/-- Countability is needed for the gaps: every change in real time has a boundary instant. -/
example : ¬ ∃ A : Set ℝ, IsCut A ∧ ¬ HasLast A ∧ ¬ HasFirst A := fun ⟨_, hA, hl, hf⟩ =>
  hA.xor.elim (fun h => hl h.1) fun h => hf h.1

/-- A first instant of time prevents the order type of the real line. -/
example : ¬ Nonempty (Ici (0 : ℝ) ≃o ℝ) := fun ⟨e⟩ => by
  let o : Ici (0 : ℝ) := ⟨0, self_mem_Ici⟩
  have h : ∀ x : Ici (0 : ℝ), o ≤ x := fun x => x.2
  have h1 : e o ≤ e (e.symm (e o - 1)) := e.monotone (h _)
  rw [e.apply_symm_apply] at h1
  linarith

/-! ### Boundary instants of states -/

/-- An open state may be there at `s` and gone at `t` without a last instant. -/
example : ¬ ∃ c ∈ Ico (-1 : ℝ) 1, c ∈ Iio (0 : ℝ) ∧ ∀ x ∈ Ioc c 1, x ∉ Iio (0 : ℝ) := by
  rintro ⟨c, -, hc, h⟩
  have hc' : c < 0 := hc
  exact h (c / 2) ⟨by linarith, by linarith⟩ (show c / 2 < 0 by linarith)

/-- In rational time also a closed state may lack a last instant: being at most the square root of
two. -/
example : ¬ ∃ c ∈ Ico (0 : ℚ) 2, (c : ℝ) ∈ Iic √2 ∧ ∀ x ∈ Ioc c 2, (x : ℝ) ∉ Iic √2 := by
  rintro ⟨c, -, hc, h⟩
  have hlt : (c : ℝ) < √2 := lt_of_le_of_ne hc fun he => irrational_sqrt_two ⟨c, he⟩
  obtain ⟨x, h1, h2⟩ := exists_rat_btwn hlt
  refine h x ⟨by exact_mod_cast h1, ?_⟩ h2.le
  have h3 : √2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  exact_mod_cast (h2.trans h3).le

/-- In discrete time an open state can have a first instant. -/
example : IsLeast ((id : ℤ → ℤ) ⁻¹' univ ∩ Ioi 0) 1 := ⟨by simp, fun x hx => by
  have : 0 < x := hx.2
  lia⟩

/-- In discrete time there need not be an intermediate stage. -/
example : Continuous (fun n : ℤ => (n : ℝ)) ∧ ∀ n : ℤ, (n : ℝ) ∈ Iic 0 ∪ Ici (1 : ℝ) := by
  refine ⟨continuous_of_discreteTopology, fun n => ?_⟩
  rcases le_or_gt n 0 with h | h
  · exact .inl (mem_Iic.2 (by exact_mod_cast h))
  · exact .inr (mem_Ici.2 (by exact_mod_cast h))

/-- If only one of two opposite states is closed, then a continuous history can change between them.
So discrete states are needed in `eq_of_discrete`. Here the state `True` is open and not closed. -/
example : ∃ f : ℝ → Prop, Continuous f ∧ ¬ f 0 ∧ f 1 :=
  ⟨fun t => 0 < t, continuous_Prop.2 isOpen_Ioi, lt_irrefl 0, one_pos⟩

/-- In discrete time the interval of transition of `exists_transition` can be empty. -/
example : Ioo (0 : ℤ) 1 = ∅ := by
  ext x
  simp only [mem_Ioo, mem_empty_iff_false, iff_false]
  lia

/-! ### Zeno sequences and the state at the limit -/

/-- A sequence that goes on for ever is no Zeno sequence for any instant. -/
example (c : ℝ) : ¬ IsZeno (fun n : ℕ => (n : ℝ)) c := fun h => by
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact (h.lt n).not_gt hn

/-- The limit is unique, so a later instant is not a limit. -/
example : ¬ IsZeno (fun n => 1 - (1 / 2 : ℝ) ^ n) 2 := fun h =>
  absurd (h.isLUB.unique isZeno_halving.isLUB) (by norm_num)

/-- A step history is not determined before the first step and after the last one. -/
example : ∃ f g : ℝ → Bool, IsStepHistory (fun n => 1 - (1 / 2 : ℝ) ^ n) lamp f ∧
    IsStepHistory (fun n => 1 - (1 / 2 : ℝ) ^ n) lamp g ∧ f 1 ≠ g 1 := by
  obtain ⟨f, hf, h1⟩ := exists_isStepHistory isZeno_halving lamp true
  obtain ⟨g, hg, h2⟩ := exists_isStepHistory isZeno_halving lamp false
  exact ⟨f, g, hf, hg, by rw [h1, h2]; decide⟩

/-- There are no Zeno sequences among the integers. -/
example (t : ℕ → ℤ) (c : ℤ) : ¬ IsZeno t c := not_isZeno (fun a b => finite_Icc a b) t c

/-- A bounded increasing sequence of rational instants need not have a limit instant. -/
example : ∃ t : ℕ → ℚ, Monotone t ∧ BddAbove (range t) ∧ ¬ ∃ c, IsLUB (range t) c := by
  obtain ⟨a, b, h, he⟩ := exists_iInter_Icc_eq_empty (T := ℚ)
  refine ⟨a, h.monotone, ⟨b 0, ?_⟩, fun ⟨c, hc⟩ => ?_⟩
  · rintro _ ⟨n, rfl⟩; exact h.le_of n 0
  · have : c ∈ ⋂ n, Icc (a n) (b n) := mem_iInter_Icc_iff.2 ⟨hc.1, by
      rintro _ ⟨n, rfl⟩
      exact hc.2 (by rintro _ ⟨m, rfl⟩; exact h.le_of m n)⟩
    rw [he] at this
    exact this

/-- Continuity is needed: these two histories agree before `0` and differ at `0`. -/
example : ∃ f g : ℝ → ℝ, (∀ s < 0, f s = g s) ∧ f 0 ≠ g 0 := by
  obtain ⟨f, g, h, h1, h2⟩ := state_undetermined (fun _ : ℝ => (0 : ℝ)) 0 0 1
  exact ⟨f, g, fun s hs => (h s hs.ne).1.trans (h s hs.ne).2.symm, by rw [h1, h2]; norm_num⟩

/-- The Hausdorff property is needed: in a space of states with the trivial topology every history
is continuous. -/
example : let _ : TopologicalSpace Bool := ⊤
    ∃ f g : ℝ → Bool, Continuous f ∧ Continuous g ∧ (∀ s < 0, f s = g s) ∧ f 0 ≠ g 0 := by
  intro _
  obtain ⟨f, g, h, h1, h2⟩ := state_undetermined (fun _ : ℝ => true) 0 true false
  exact ⟨f, g, continuous_top, continuous_top,
    fun s hs => (h s hs.ne).1.trans (h s hs.ne).2.symm, by rw [h1, h2]; decide⟩

/-- Two continuous histories with the same states at the instants of a Zeno sequence: the hypotheses
of the uniqueness theorem hold for the constant history. -/
example : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) (Iic 1) 1 := continuousWithinAt_const

/-- The lamp is on after the step `0` and off after the step `1`. -/
example : lamp 0 = true ∧ lamp 1 = false ∧ lamp 2 = true := by decide

/-! ### Nested intervals -/

/-- Sequences that are not nested. -/
example : ¬ IsNested (fun n : ℕ => (n : ℝ)) fun _ => 0 := fun h => by
  have := h.le 1
  norm_num at this

/-- In real time nested intervals have a common instant, for example these with two of them. -/
example : ⋂ _ : ℕ, Icc (0 : ℝ) 1 ≠ {0} := fun h => by
  have : (1 : ℝ) ∈ ⋂ _ : ℕ, Icc (0 : ℝ) 1 := by simp
  rw [h] at this
  norm_num at this

/-- Open nested intervals can have no instant in common, even in real time. -/
example : ⋂ n : ℕ, Ioo (0 : ℝ) ((1 / 2) ^ n) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rw [mem_iInter] at hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (hx 0).1 (by norm_num : (1 / 2 : ℝ) < 1)
  exact (hx n).2.not_gt hn

end TemporalTopologyTest.Sanity
