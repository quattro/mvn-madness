import GaussianEndpoint.SlopeOrder
import GaussianEndpoint.EndpointObstruction

/-! Exact ordinary differential order of the minimizing bivariate fiber coordinate
over the rational endpoint parameter. -/
namespace GaussianEndpoint.EndpointOrder
open Filter IntermediateField MeromorphicGerm
open scoped Topology Differential IntermediateField Matrix.Norms.Frobenius
noncomputable section

private theorem descend {B C K : Type*} [Field B] [Field C] [Field K] [Algebra B K] [Algebra C K]
    (coeff : ∀ c : C, IsAlgebraic B (algebraMap C K c)) {z : K} (hz : IsAlgebraic C z) :
    IsAlgebraic B z := by
  let A := algebraicClosure B K
  let f : C →+* A := (algebraMap C K).codRestrict A.toSubring (fun c => mem_algebraicClosure_iff.mpr (coeff c))
  let : Algebra C A := f.toAlgebra
  let : IsScalarTower C A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : IsAlgebraic A z := hz.extendScalars f.injective
  exact (isIntegral_trans (R := B) _ h.isIntegral).isAlgebraic

private theorem adjoin_coeff {B C K : Type*} [Field B] [Field C] [Field K] [Algebra B K] [Algebra C K]
    (w : K) (coeff : ∀ c : C, IsAlgebraic B (algebraMap C K c)) (x : C⟮w⟯) :
    IsAlgebraic B⟮w⟯ (algebraMap C⟮w⟯ K x) := by
  let A := algebraicClosure B⟮w⟯ K
  apply mem_algebraicClosure_iff.mp
  change (x : K) ∈ A
  apply adjoin_induction (motive := fun z _ => z ∈ A) (s := {w}) (x := x.val) (h := x.property)
  · intro z h
    exact (Set.mem_singleton_iff.mp h) ▸ A.algebraMap_mem (AdjoinSimple.gen B w)
  · intro c
    exact mem_algebraicClosure_iff.mpr ((coeff c).extendScalars (algebraMap B B⟮w⟯).injective)
  · exact fun _ _ _ _ => A.add_mem
  · exact fun _ _ => A.inv_mem
  · exact fun _ _ _ _ => A.mul_mem

theorem exact_order {a : ℝ} (D : SpectralLogData (Coefficients a) (At a))
    (ht : Transcendental (Coefficients a) D.w) (wr : IsAlgebraic (Coefficients a)⟮D.R⟯ D.w) :
    Transcendental (RationalParameter a)⟮D.w⟯ D.w′ ∧
    IsAlgebraic ((RationalParameter a)⟮D.w⟯)⟮D.w′⟯ D.w′′ := by
  let C := Coefficients a
  let B := RationalParameter a
  have ty : Transcendental C (D.Y+D.Y⁻¹) := by
    apply spectralRoot_transcendental D.s₀ D.s₂ D.p₀ D.p₁ D.p₂ D.w _ D.p₁_ne ht
    rw [← D.sum_eq, ← D.product_eq]; ring
  have t₁ : Transcendental C⟮D.w⟯ D.w′ := by
    intro h
    obtain ⟨F,tower,hm⟩ := exists_rank_one_stage_of_first_order D.w h
    exact transcendental_over_rank_one_tower D ht tower
      (show IsAlgebraic F D.w from isAlgebraic_algebraMap (x := (⟨D.w,hm⟩ : F)))
  have h₂ := SlopeField.second_order D.w D.X D.Y D.R D.lX D.lY D.stationary D.logX_deriv
    D.logY_deriv D.X_algebraic D.Y_algebraic D.R_algebraic wr (reciprocalArgument_transcendental _ ty) t₁
  have bc (c : C) : IsAlgebraic B (algebraMap C (At a) c) := mem_algebraicClosure_iff.mp c.property
  have cb (b : B) : IsAlgebraic C (algebraMap B (At a) b) := by
    let c : C := ⟨b,mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (R := B) (A := At a) (x := b))⟩
    exact isAlgebraic_algebraMap (R := C) (A := At a) (x := c)
  exact ⟨fun h => t₁ (descend (adjoin_coeff D.w cb) h), descend (adjoin_coeff D.w′ (adjoin_coeff D.w bc)) h₂⟩

/-- On every sufficiently nearby nonzero-mean slice the actual unique minimizer
has an algebraic differential equation of order two and none of order one. -/
theorem minimizing_fiber_exact_order :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          let w := ofReal _ h
          Transcendental (RationalParameter p.1)⟮w⟯ w′ ∧
            IsAlgebraic ((RationalParameter p.1)⟮w⟯)⟮w′⟯ w′′ := by
  obtain ⟨g,hg,h0,hn⟩ := minimizing_spectral_data
  refine ⟨g,hg,h0,?_⟩
  filter_upwards [hn] with p h he
  obtain ⟨hm,ha,D,hw,ht,wr⟩ := h he
  exact ⟨hm,ha,hw ▸ exact_order D ht wr⟩

end
end GaussianEndpoint.EndpointOrder
