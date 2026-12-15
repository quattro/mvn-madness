import GaussianFisherCertificate.Bounds
import GaussianFisherCertificate.Crossing
import GaussianFisherCertificate.Specialization

namespace GaussianFisherCertificate

/-- Two distinct minimizers of the scalar energy over the normalized gauge interval. -/
theorem scalarEnergy_has_two_minimizers :
    ∃ s ∈ Set.Ioo (11 : ℝ) 12, ∃ x ∈ Set.Icc (0 : ℝ) (13 / 20),
      ∃ y ∈ Set.Icc (13 / 20 : ℝ) 1,
        x < 13 / 20 ∧ 13 / 20 < y ∧
          IsMinOn (scalarEnergy s) (Set.Icc 0 1) x ∧
            IsMinOn (scalarEnergy s) (Set.Icc 0 1) y :=
  exists_two_minimizers_of_crossing (by norm_num) continuous_scalarEnergy
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    rightLosesAtEleven leftLosesAtTwelve separatorLoses

#print axioms scalarEnergy_has_two_minimizers

end GaussianFisherCertificate
