import GaussianEndpoint.Midpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Matrix

/-! Two absolute-arc-length samples yield a polynomial equation for the endpoint skew. -/

namespace GaussianEndpoint.ArcLength

open Matrix Polynomial Midpoint

variable {K S E : Type*} [Field K] [CommRing S] [Field E]
  [Algebra K S] [Algebra K E] [Algebra S E] [IsScalarTower K S E]

abbrev Mat (R : Type*) := Matrix (Fin 5) (Fin 5) R

/-- The polynomial triangular factor is the endpoint triangular factor
with its skew replaced by the indeterminate. The coefficients can be
extended from the endpoint field to any algebra. -/
noncomputable def polynomialFactor (S : Type*) [CommRing S] [Algebra K S]
    (u v : K) : Mat S[X] :=
  let c := (C : S →+* S[X]).comp (algebraMap K S)
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     c u, c v, 1, 0, 0;
     c (-(u^2)/2), X-c (u*v/2), c (-u), 1, 0;
     -X-c (u*v/2), c (-(v^2)/2), c (-v), 0, 1]

noncomputable def polynomialLift (S : Type*) [CommRing S] [Algebra K S]
    (t : Coordinates K) : Mat S[X] :=
  let c := (C : S →+* S[X]).comp (algebraMap K S)
  polynomialFactor S t.u t.v * (liftBlocks t.p t.q t.r t.a t.b t.c).map c *
    (polynomialFactor S t.u t.v).transpose

private theorem eval_factor (u v : K) (w : E) :
    (polynomialFactor S u v).map (aeval w) =
      liftFactor (algebraMap K E u) (algebraMap K E v) w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polynomialFactor, liftFactor, ← IsScalarTower.algebraMap_apply K S E,
      map_ofNat]

private theorem eval_blocks (t : Coordinates K) (w : E) :
    ((liftBlocks t.p t.q t.r t.a t.b t.c).map
      ((C : S →+* S[X]).comp (algebraMap K S))).map (aeval w) =
      liftBlocks (algebraMap K E t.p) (algebraMap K E t.q) (algebraMap K E t.r)
        (algebraMap K E t.a) (algebraMap K E t.b) (algebraMap K E t.c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [liftBlocks, IsScalarTower.algebraMap_apply K S E]

theorem eval_polynomialLift (t : Coordinates K) (w : E) :
    (polynomialLift S t).map (aeval w) = t.liftOver w := by
  have ht : (polynomialFactor S t.u t.v).transpose.map (aeval w) =
      ((polynomialFactor S t.u t.v).map (aeval w)).transpose := rfl
  rw [polynomialLift, Matrix.map_mul, Matrix.map_mul, ht, eval_factor, eval_blocks]
  rfl

/-- Matrix of commutator polynomials with the given intermediate lift. -/
noncomputable def commutatorPolynomial (H : Mat S) (t : Coordinates K) : Mat S[X] :=
  H.map C * polynomialLift S t - polynomialLift S t * H.map C

theorem eval_commutator (H : Mat S) (t : Coordinates K) (w : E) (i j : Fin 5) :
    aeval w (commutatorPolynomial H t i j) =
      (H.map (algebraMap S E) * t.liftOver w - t.liftOver w * H.map (algebraMap S E)) i j := by
  have hH : (H.map C).map (aeval w) = H.map (algebraMap S E) := by
    ext k l
    simp
  change aeval w (((H.map C * polynomialLift S t) i j) -
    ((polynomialLift S t * H.map C) i j)) = _
  rw [map_sub]
  change ((H.map C * polynomialLift S t).map (aeval w)) i j -
    ((polynomialLift S t * H.map C).map (aeval w)) i j = _
  simp only [Matrix.map_mul, hH, eval_polynomialLift, Matrix.sub_apply]

/-- A commuting actual gauge is algebraic whenever one trial gauge
fails to commute and the intermediate lift has algebraic entries. -/
theorem skew_algebraic_of_commutation (H : Mat E) (t : Coordinates K) (w z : E)
    (hH : ∀ i j, IsAlgebraic K (H i j)) (hw : Commute H (t.liftOver w))
    (hz : ¬ Commute H (t.liftOver z)) : IsAlgebraic K w := by
  classical
  let A := Subalgebra.algebraicClosure K E
  let H' : Mat A := fun i j ↦ ⟨H i j, hH i j⟩
  have hmap : H'.map (algebraMap A E) = H := rfl
  have hp : ∃ i j, commutatorPolynomial H' t i j ≠ 0 := by
    by_contra! h
    apply hz
    apply sub_eq_zero.mp
    ext i j
    have he := eval_commutator H' t z i j
    rw [h i j, map_zero, hmap] at he
    exact he.symm
  obtain ⟨i, j, hp⟩ := hp
  have hw' : IsAlgebraic A w := by
    refine ⟨commutatorPolynomial H' t i j, hp, ?_⟩
    rw [eval_commutator, hmap, hw.eq, sub_self, Matrix.zero_apply]
  exact hw'.restrictScalars K

/-- In the arc-length argument, the second sample provides the
precision of the square of the first lift. -/
theorem skew_algebraic_of_two_samples (m t : Coordinates K) (η w z : E) (p₂ : K)
    (hlead : m.p^2+m.q^2 ≠ 0) (h₂ : (m.liftOver η ^ 2) 0 0 = algebraMap K E p₂)
    (hw : Commute (m.liftOver η) (t.liftOver w))
    (hz : ¬ Commute (m.liftOver η) (t.liftOver z)) : IsAlgebraic K w :=
  skew_algebraic_of_commutation _ t w z
    (liftOver_algebraic m η (midpoint_skew_algebraic m p₂ η hlead h₂)) hw hz

/-- A transcendental gauge prevents the two samples from both lying in
the coordinate field when the commutator has a nonzero trial value. -/
theorem no_two_samples_of_transcendental (t : Coordinates K) (w : E)
    (hw : Transcendental K w) :
    ¬ ∃ (m : Coordinates K) (η z : E) (p₂ : K), m.p^2+m.q^2 ≠ 0 ∧
      (m.liftOver η ^ 2) 0 0 = algebraMap K E p₂ ∧
      Commute (m.liftOver η) (t.liftOver w) ∧ ¬ Commute (m.liftOver η) (t.liftOver z) := by
  rintro ⟨m, η, z, p₂, hl, h₂, hc, hn⟩
  exact hw (skew_algebraic_of_two_samples m t η w z p₂ hl h₂ hc hn)

/-- At the manuscript's base endpoint, gauge one is a concrete
noncommuting trial for every diagonal lift with distinct first and last
entries. This is the same off-diagonal entry as in the derivative test. -/
theorem base_trial_noncommuting {F : Type*} [Field F] [CharZero F]
    (d : Fin 5 → F) (hd : d 0 ≠ d 4) :
    ¬ Commute (diagonal d) (lift (1/8) 0 (1/2) 8 0 2 0 0 (1 : F)) := by
  intro hc
  have he := congrFun (congrFun hc.eq 0) 4
  rw [diagonal_mul, mul_diagonal, first_row] at he
  norm_num at he
  apply hd
  exact mul_left_cancel₀ (by norm_num : (1/8 : F) ≠ 0)
    (by simpa only [mul_comm] using he)

/-- At the base endpoint the first and last eigenvalues of a positive
power are distinct. -/
noncomputable def basePower (τ : ℝ) : Mat ℝ :=
  diagonal (fun i ↦ (![1/8, 1/2, 1, 8, 2] i : ℝ) ^ τ)

theorem base_power_trial_noncommuting (τ : ℝ) (hτ : 0 < τ) :
    ¬ Commute (basePower τ) (lift (1/8) 0 (1/2) 8 0 2 0 0 (1 : ℝ)) := by
  apply base_trial_noncommuting
  exact (Real.rpow_lt_rpow (by norm_num : 0 ≤ (1/8 : ℝ)) (by norm_num : (1/8 : ℝ) < 2) hτ).ne

/-- The same trial gauge works on a neighborhood for continuous families
of lifts passing through the diagonal base point. -/
theorem base_trial_persists {P : Type*} [TopologicalSpace P] (p : P)
    (H G : P → Mat ℝ) (hH : ContinuousAt H p) (hG : ContinuousAt G p)
    (τ : ℝ) (hτ : 0 < τ) (hbaseH : H p = basePower τ)
    (hbaseG : G p = lift (1/8) 0 (1/2) 8 0 2 0 0 1) :
    ∀ᶠ x in nhds p, ¬ Commute (H x) (G x) := by
  have hc : ContinuousAt (fun x ↦ H x * G x - G x * H x) p :=
    (hH.mul hG).sub (hG.mul hH)
  have hn : H p * G p - G p * H p ≠ 0 := by
    rw [hbaseH, hbaseG, sub_ne_zero]
    exact base_power_trial_noncommuting τ hτ
  filter_upwards [hc.eventually_ne hn] with x hx
  exact fun hcomm ↦ hx (sub_eq_zero.mpr hcomm.eq)

end GaussianEndpoint.ArcLength
