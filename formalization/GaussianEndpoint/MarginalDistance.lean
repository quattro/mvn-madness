import GaussianEndpoint.MarginalPaths

/-! Equality of distances at product endpoints, and projection of
arbitrary constant-speed minimizers between those endpoints. -/
namespace GaussianEndpoint.Marginal
open HorizontalMetric AffineFisher
open scoped ENNReal
noncomputable section
variable {n : ℕ} {x y : Point}

abbrev Between (x y : Joint n) := {C : Curve n // C.coordinates 0 = x ∧ C.coordinates 1 = y}

def distance (x y : Joint n) : ℝ≥0∞ := ⨅ C : Between x y, ENNReal.ofReal C.val.length

def Minimizes (x y : Joint n) (C : Curve n) : Prop :=
  (C.coordinates 0 = x ∧ C.coordinates 1 = y) ∧
    (∀ P : Between x y, C.length ≤ P.val.length) ∧
    ∀ s ∈ Set.Icc 0 1, Real.sqrt (C.fisherSq s) = C.length

def extend (n : ℕ) (C : GaussianCurve.Between x y) : Between (product n x) (product n y) :=
  ⟨Curve.embed n C.val, congrArg (product n) C.property.1, congrArg (product n) C.property.2⟩

def project (C : Between (product n x) (product n y)) : GaussianCurve.Between x y :=
  ⟨C.val.marginal,congrArg Prod.fst C.property.1,congrArg Prod.fst C.property.2⟩

theorem product_distance (n : ℕ) (x y : Point) :
    distance (product n x) (product n y) = AffineFisher.distance x y := by
  apply le_antisymm <;> apply le_iInf <;> intro C
  · exact (iInf_le (fun P : Between _ _ ↦ ENNReal.ofReal P.val.length) (extend n C)).trans
      (le_of_eq (congrArg ENNReal.ofReal (Curve.embed_length n C.val)))
  · exact (iInf_le (fun P : GaussianCurve.Between x y ↦ ENNReal.ofReal P.val.fisherLength)
      (project C)).trans (ENNReal.ofReal_le_ofReal C.val.length_le)

theorem product_minimizes (n : ℕ) {C : GaussianCurve} (h : AffineFisher.Minimizes x y C) :
    Minimizes (product n x) (product n y) (Curve.embed n C) := by
  refine ⟨⟨congrArg (product n) h.1.1,congrArg (product n) h.1.2⟩,?_,?_⟩
  · intro P
    rw [Curve.embed_length]
    exact (h.2.1 (project P)).trans P.val.length_le
  · intro s hs
    rw [Curve.embed_speed,Curve.embed_length]
    exact h.2.2 s hs

/-- Equality of the two lengths forces equality in the pointwise speed
bound everywhere on the segment, including both endpoints. -/
theorem project_minimizer {C : Curve n} (h : Minimizes (product n x) (product n y) C) :
    AffineFisher.Minimizes x y C.marginal ∧ C.length = C.marginal.fisherLength := by
  have least (P : GaussianCurve.Between x y) : C.length ≤ P.val.fisherLength :=
    (h.2.1 (extend n P)).trans_eq (Curve.embed_length n P.val)
  have eq : C.length = C.marginal.fisherLength :=
    (least (project ⟨C,h.1⟩)).antisymm C.length_le
  refine ⟨⟨(project ⟨C,h.1⟩).property,fun P ↦ eq.ge.trans (least P),?_⟩,eq⟩
  intro s hs
  have bound (t : ℝ) : Real.sqrt (C.marginal.fisherSq t) ≤ Real.sqrt (C.fisherSq t) :=
    Real.sqrt_le_sqrt (C.projection t)
  rw [← eq, ← h.2.2 s hs]
  apply (bound s).antisymm
  by_contra! bad
  have lt : C.marginal.fisherLength < C.length :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := (0:ℝ)) (b := 1) zero_lt_one C.marginal.fisherSq_continuous.sqrt.continuousOn
      C.continuous_speed.continuousOn (fun t _ ↦ bound t) ⟨s,hs,bad⟩
  exact lt.ne eq.symm

end
end GaussianEndpoint.Marginal
