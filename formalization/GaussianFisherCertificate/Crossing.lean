import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

namespace GaussianFisherCertificate

open Set

/-- A strict change in the order of the two restricted minima produces
two distinct global minimizers over the full gauge interval. -/
theorem exists_two_minimizers_of_crossing {E : ℝ → ℝ → ℝ}
    {start finish lo cut hi probeLeft probeRight : ℝ}
    (parameterLe : start ≤ finish)
    (joint : Continuous (Function.uncurry E))
    (leftProbe : probeLeft ∈ Icc lo cut) (rightProbe : probeRight ∈ Icc cut hi)
    (startLeft : ∀ z ∈ Icc cut hi, E start probeLeft < E start z)
    (finishRight : ∀ z ∈ Icc lo cut, E finish probeRight < E finish z)
    (barrier : ∀ s ∈ Icc start finish, E s probeLeft < E s cut) :
    ∃ s ∈ Ioo start finish, ∃ x ∈ Icc lo cut, ∃ y ∈ Icc cut hi,
      x < cut ∧ cut < y ∧ IsMinOn (E s) (Icc lo hi) x ∧ IsMinOn (E s) (Icc lo hi) y := by
  let leftValue (s : ℝ) := sInf (E s '' Icc lo cut)
  let rightValue (s : ℝ) := sInf (E s '' Icc cut hi)
  have continuousLeft : ContinuousOn leftValue (Icc start finish) :=
    (isCompact_Icc.continuous_sInf (f := E) (K := Icc lo cut) joint).continuousOn
  have continuousRight : ContinuousOn rightValue (Icc start finish) :=
    (isCompact_Icc.continuous_sInf (f := E) (K := Icc cut hi) joint).continuousOn
  have continuousAtParam (s : ℝ) : Continuous (E s) :=
    joint.comp (continuous_const.prodMk continuous_id)
  have leastLeft (s : ℝ) :
      IsLeast (E s '' Icc lo cut) (leftValue s) :=
    (isCompact_Icc.image_of_continuousOn (continuousAtParam s).continuousOn).isLeast_sInf
      ⟨E s probeLeft, probeLeft, leftProbe, rfl⟩
  have leastRight (s : ℝ) :
      IsLeast (E s '' Icc cut hi) (rightValue s) :=
    (isCompact_Icc.image_of_continuousOn (continuousAtParam s).continuousOn).isLeast_sInf
      ⟨E s probeRight, probeRight, rightProbe, rfl⟩
  have startMem : start ∈ Icc start finish := ⟨le_rfl, parameterLe⟩
  have finishMem : finish ∈ Icc start finish := ⟨parameterLe, le_rfl⟩
  have startLt : leftValue start < rightValue start := by
    obtain ⟨z, hz, hvalue⟩ := (leastRight start).1
    calc
      leftValue start ≤ E start probeLeft := (leastLeft start).2
        ⟨probeLeft, leftProbe, rfl⟩
      _ < E start z := startLeft z hz
      _ = rightValue start := hvalue
  have finishLt : rightValue finish < leftValue finish := by
    obtain ⟨z, hz, hvalue⟩ := (leastLeft finish).1
    calc
      rightValue finish ≤ E finish probeRight := (leastRight finish).2
        ⟨probeRight, rightProbe, rfl⟩
      _ < E finish z := finishRight z hz
      _ = leftValue finish := hvalue
  obtain ⟨s, hs, equalMin⟩ := isPreconnected_Icc.intermediate_value₂ startMem finishMem
    continuousLeft continuousRight startLt.le finishLt.le
  have inside : s ∈ Ioo start finish := by
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · intro h
      subst s
      exact (ne_of_lt startLt) equalMin
    · intro h
      subst s
      exact (ne_of_lt finishLt) equalMin.symm
  obtain ⟨x, hx, energyX⟩ := (leastLeft s).1
  obtain ⟨y, hy, energyY⟩ := (leastRight s).1
  have equalEnergy : E s x = E s y := energyX.trans (equalMin.trans energyY.symm)
  have belowBarrier : E s x < E s cut := by
    rw [energyX]
    exact ((leastLeft s).2 ⟨probeLeft, leftProbe, rfl⟩).trans_lt (barrier s hs)
  have xLt : x < cut := lt_of_le_of_ne hx.2
    (fun eq => (ne_of_lt belowBarrier) (congrArg (E s) eq))
  have yGt : cut < y := lt_of_le_of_ne hy.1
    (fun eq => (ne_of_lt belowBarrier) (equalEnergy.trans (congrArg (E s) eq).symm))
  have minX : IsMinOn (E s) (Icc lo hi) x := isMinOn_iff.mpr fun z hz => by
    rcases le_total z cut with h | h
    · rw [energyX]
      exact (leastLeft s).2 ⟨z, ⟨hz.1, h⟩, rfl⟩
    · rw [energyX, equalMin]
      exact (leastRight s).2 ⟨z, ⟨h, hz.2⟩, rfl⟩
  have minY : IsMinOn (E s) (Icc lo hi) y := isMinOn_iff.mpr fun z hz => by
    rw [← equalEnergy]
    exact isMinOn_iff.mp minX z hz
  exact ⟨s, inside, x, hx, y, hy, xLt, yGt, minX, minY⟩

end GaussianFisherCertificate
