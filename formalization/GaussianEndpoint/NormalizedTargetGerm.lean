import GaussianEndpoint.OutputGermField

/-! The diagonal endpoint's rational coordinate germs on each slice of the
normalized chart, with arbitrary second variance and mean components. -/
namespace GaussianEndpoint.NormalizedWitness
open MeromorphicGerm IntermediateField OutputGermField Filter

noncomputable section

private def constant {a : ℝ} (F : IntermediateField (RationalParameter a) (At a)) (x : ℝ) : F :=
  algebraMap (RationalParameter a) F (algebraMap ℂ (RationalParameter a) (x : ℂ))

private def parameter {a : ℝ} (F : IntermediateField (RationalParameter a) (At a)) : F :=
  algebraMap (RationalParameter a) F (AdjoinSimple.gen ℂ (coordinate a))

def targetCoordinates {a : ℝ} (b u v : ℝ) (F : IntermediateField (RationalParameter a) (At a)) :
    Midpoint.Coordinates F :=
  ⟨(parameter F)⁻¹,0,(constant F b)⁻¹,parameter F,0,constant F b,constant F u,constant F v⟩

theorem targetCoordinates_invertible {a : ℝ} {b : ℝ} (hb : b ≠ 0) (u v : ℝ)
    (F : IntermediateField (RationalParameter a) (At a)) :
    (targetCoordinates b u v F).p * (targetCoordinates b u v F).r - (targetCoordinates b u v F).q^2 ≠ 0 := by
  have h : coordinate a ≠ 0 := fun hz => parameter_transcendental a (hz ▸ isAlgebraic_zero)
  have hg : AdjoinSimple.gen ℂ (coordinate a) ≠ 0 := fun hz => h (congrArg Subtype.val hz)
  simpa only [targetCoordinates,parameter,constant,ne_eq,zero_pow (by decide : 2 ≠ 0),sub_zero]
    using mul_ne_zero (inv_ne_zero ((map_ne_zero (algebraMap (RationalParameter a) F)).2 hg))
      (inv_ne_zero ((map_ne_zero (algebraMap (RationalParameter a) F)).2
        ((map_ne_zero (algebraMap ℂ (RationalParameter a))).2 (Complex.ofReal_ne_zero.mpr hb))))

theorem target_value {a : ℝ} (b u v : ℝ) (F : IntermediateField (RationalParameter a) (At a))
    (w : ℝ → ℝ) :
    matrixValue a (fun t => diagonalLift t b u v (w t)) =
      (targetCoordinates b u v F).liftOver (realValue a w) := by
  unfold diagonalLift
  rw [matrixValue_lift]
  have hi : realValue a (fun t : ℝ => t⁻¹) = algebraMap F (Value a) (parameter F)⁻¹ := by
    rw [map_inv₀]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun x => Complex.ofReal_inv x
  have hb : realValue a (fun _ : ℝ => b⁻¹) = algebraMap F (Value a) (constant F b)⁻¹ := by
    rw [map_inv₀]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun _ => Complex.ofReal_inv b
  change lift _ _ _ _ _ _ _ _ _ =
    lift (algebraMap F (Value a) (parameter F)⁻¹) _ (algebraMap F (Value a) (constant F b)⁻¹) _ _ _ _ _ _
  rw [hi,hb]
  congr 1

end
end GaussianEndpoint.NormalizedWitness
