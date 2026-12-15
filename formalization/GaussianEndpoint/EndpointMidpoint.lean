import GaussianEndpoint.EndpointObstruction

/-! The matrix-square midpoint test specialized to the bivariate endpoint and
its minimizing germ. All eight Gaussian coordinates of the putative midpoint
may belong to the output field. Its hidden skew is allowed to be any germ. -/
namespace GaussianEndpoint
open MeromorphicGerm Filter IntermediateField
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

def targetGerm {a : ℝ} (e : ℝ) (F : IntermediateField (RationalParameter a) (At a)) :
    Midpoint.Coordinates F :=
  let t := algebraMap (RationalParameter a) F (AdjoinSimple.gen ℂ (coordinate a))
  let u := algebraMap (RationalParameter a) F (algebraMap ℂ (RationalParameter a) (e : ℂ))
  ⟨t⁻¹, 0, 2⁻¹, t, 0, 2, u, u⟩

theorem targetGerm_invertible {a : ℝ} (e : ℝ) (F : IntermediateField (RationalParameter a) (At a)) :
    (targetGerm e F).p*(targetGerm e F).r-(targetGerm e F).q^2 ≠ 0 := by
  have h : coordinate a ≠ 0 := by
    intro hz
    exact parameter_transcendental a (hz ▸ isAlgebraic_zero)
  have h' : AdjoinSimple.gen ℂ (coordinate a) ≠ 0 :=
    fun hz => h (congrArg Subtype.val hz)
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap (RationalParameter a) F).injective
  simpa [targetGerm] using (mul_ne_zero
    (inv_ne_zero ((map_ne_zero (algebraMap (RationalParameter a) F)).2 h'))
    (inv_ne_zero (by norm_num : (2 : F) ≠ 0)))

/-- The minimizing endpoint lift has no square-root Gaussian representative
with its coordinates in a finite rank-one differential tower, provided that
the Gaussian precision has nonzero squared first-row norm. This last condition
holds at any real positive-definite Gaussian midpoint. -/
theorem rank_one_midpoint_obstruction :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneTower F →
            ¬ ∃ (m : Midpoint.Coordinates F) (η : At p.1), m.p^2 + m.q^2 ≠ 0 ∧
                m.liftOver η ^ 2 = (targetGerm p.2 F).liftOver (ofReal _ h) := by
  obtain ⟨g,hg,hg0,hn⟩ := rank_one_endpoint_obstruction
  refine ⟨g,hg,hg0,?_⟩
  filter_upwards [hn] with p hp he
  obtain ⟨hm,h,ht⟩ := hp he
  exact ⟨hm,h,fun F tower => Midpoint.no_midpoint_of_transcendental _ _
    (targetGerm_invertible p.2 F) (ht F tower)⟩

end
end GaussianEndpoint
