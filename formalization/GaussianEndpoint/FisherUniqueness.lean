import GaussianEndpoint.FisherDistance
import GaussianEndpoint.SPDRigidity

/-! Rigidity of Fisher length minimizers, with and without a unique
endpoint representative. -/
namespace GaussianEndpoint.FisherDistance
open Matrix Filter HorizontalMetric HorizontalMetric.GaussianCurve
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

/-- A Gaussian competitor minimizes length and runs at constant speed on
the segment [0,1]. -/
def IsMinimizer {a b u v : ℝ} (C : Between source (target a b u v)) : Prop :=
  (∀ P : Between source (target a b u v), C.val.fisherLength ≤ P.val.fisherLength) ∧
  ∀ t ∈ Set.Icc 0 1, Real.sqrt (C.val.fisherSq t) = C.val.fisherLength

/-- For every constant-speed Fisher minimizer, the endpoint of its own
horizontal lift minimizes the radius; the entire lift is the real power path
to that endpoint. This holds also when the endpoint fiber has ties. -/
theorem horizontal_power_of_minimizer {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (C : Between source (target a b u v)) (hm : IsMinimizer C) :
    let z := C.val.horizontalGauge 0 0
    let G := diagonalLift a b u v (z 1)
    (∀ k, SPDDistance.radius G ≤ SPDDistance.radius (diagonalLift a b u v k)) ∧
    ∀ t ∈ Set.Icc 0 1, C.val.matrixLift z t = SPDDistance.powerPath G t := by
  let z := C.val.horizontalGauge 0 0
  let A := C.val.matrixLift z
  have h0 : A 0 = 1 := by
    change C.val.matrixLift z 0 = 1
    rw [matrixLift_at_target C.val (a := 1) (b := 1) (u := 0) (v := 0) C.property.1
      (by norm_num) (by norm_num),show z 0 = 0 from C.val.horizontalGauge_initial 0 0,diagonalLift_source]
  have h1 : A 1 = diagonalLift a b u v (z 1) := matrixLift_at_target C.val C.property.2 ha hb z
  have hs : SPDDistance.Smooth A := matrixLift_smooth C.val (C.val.horizontalGauge_contDiff 0 0)
  have hp := matrixLift_posDef C.val z
  have hlow : SPDDistance.radius (A 1) ≤ C.val.fisherLength :=
    (SPDDistance.identity_distance_lower_bound hs hp h0).trans_eq (C.val.horizontalGauge_preserves_length 0 0)
  have hupper (k : ℝ) : C.val.fisherLength ≤ SPDDistance.radius (diagonalLift a b u v k) := by
    obtain ⟨P,_,_,_,hlen⟩ := projected_power ha hb u v k
    exact (hm.1 P).trans hlen
  have hlen := le_antisymm (h1 ▸ hupper (z 1) : C.val.fisherLength ≤ SPDDistance.radius (A 1)) hlow
  refine ⟨fun k => h1 ▸ hlow.trans (hupper k),?_⟩
  intro t ht
  rw [← h1]
  apply SPDDistance.identity_minimizer_unique hs hp h0 _ ht
  intro s hmem
  change Real.sqrt (C.val.liftedSq z s) = _
  rw [C.val.horizontalGauge_preserves_speed,(hm.2 s hmem),hlen]

/-- At half the Fisher arc length, squaring the horizontal lift recovers the
minimizing representative, for every constant-speed minimizer. -/
theorem minimizer_midpoint_sq {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (C : Between source (target a b u v)) (hm : IsMinimizer C) :
    let z := C.val.horizontalGauge 0 0
    C.val.matrixLift z (1/2)^2 = diagonalLift a b u v (z 1) := by
  let z := C.val.horizontalGauge 0 0
  change C.val.matrixLift z (1/2)^2 = diagonalLift a b u v (z 1)
  rw [(horizontal_power_of_minimizer ha hb C hm).2 (1/2) (by constructor <;> norm_num)]
  exact SPDDistance.powerPath_half_sq (diagonalLift_posDef a b u v (z 1) ha hb)

private theorem radius_eq_energy {G H : SPDDistance.M} (eq : SPDDistance.radius G = SPDDistance.radius H) :
    SpectralEnergy.logEnergy G = SpectralEnergy.logEnergy H := by
  have nn (A : SPDDistance.M) : 0 ≤ SpectralEnergy.logEnergy A/2 := by
    rw [SpectralEnergy.logEnergy_eq_frobenius]
    positivity
  have h := congrArg (fun r : ℝ => r^2) eq
  change (Real.sqrt (SpectralEnergy.logEnergy G/2))^2 = (Real.sqrt (SpectralEnergy.logEnergy H/2))^2 at h
  rw [Real.sq_sqrt (nn G),Real.sq_sqrt (nn H)] at h
  linarith

/-- If a fiber has a unique minimizing log energy then every minimizing
Gaussian lift has the same endpoint and power parameterization. -/
theorem minimizer_lift_eq {a b u v w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmin : ∀ k, SpectralEnergy.logEnergy (diagonalLift a b u v w) ≤
      SpectralEnergy.logEnergy (diagonalLift a b u v k))
    (hunique : ∀ k, SpectralEnergy.logEnergy (diagonalLift a b u v k) =
      SpectralEnergy.logEnergy (diagonalLift a b u v w) → k = w)
    (C : Between source (target a b u v)) (hm : IsMinimizer C) :
    let z := C.val.horizontalGauge 0 0
    z 1 = w ∧ ∀ t ∈ Set.Icc 0 1, C.val.matrixLift z t = SPDDistance.powerPath (diagonalLift a b u v w) t := by
  let z := C.val.horizontalGauge 0 0
  obtain ⟨hrep,hpow⟩ := horizontal_power_of_minimizer ha hb C hm
  have hle : SPDDistance.radius (diagonalLift a b u v w) ≤ SPDDistance.radius (diagonalLift a b u v (z 1)) :=
    Real.sqrt_le_sqrt (by linarith [hmin (z 1)])
  have he : z 1 = w := hunique _ (radius_eq_energy (le_antisymm (hrep w) hle))
  exact ⟨he,fun t ht => he ▸ hpow t ht⟩

/-- The five projected coordinates of a Gaussian do not depend on its skew
representative. -/
theorem recover_coordinates (C : GaussianCurve) (z : ℝ → ℝ) (s : ℝ) :
    let G := C.matrixLift z s
    (SelfDualChart.meanU G,SelfDualChart.meanV G,SelfDualChart.covA G,
      SelfDualChart.covB G,SelfDualChart.covC G) = C.coordinates s := by
  have h := SelfDualChart.coordinates_lift (C.positive s) (C.inverse s) (C.u s) (C.v s) (z s)
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 h.2.2.2.2.1)))

/-- Near the witness, the projected minimizing path exists and every
constant-speed Fisher minimizer has the same Gaussian coordinates at every
fraction of its length. -/
theorem analytic_witness_unique_paths :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∃ C : Between source (target p.1 2 p.2 p.2), IsMinimizer C ∧
      ∀ P : Between source (target p.1 2 p.2 p.2), IsMinimizer P →
        (∀ t ∈ Set.Icc 0 1, P.val.coordinates t = C.val.coordinates t) ∧
        (P.val.matrixLift (P.val.horizontalGauge 0 0) (1/2))^2 = diagonalLift p.1 2 p.2 p.2 (g p) := by
  obtain ⟨g,hg,h0,hm⟩ := Stationarity.analytic_minimizer
  refine ⟨g,hg,h0,?_⟩
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 0 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  filter_upwards [ha,hm,SpectralEnergy.eventually_witness_energy] with p hp hm he heps
  have minE (k : ℝ) : SpectralEnergy.logEnergy (diagonalLift p.1 2 p.2 p.2 (g p)) ≤
      SpectralEnergy.logEnergy (diagonalLift p.1 2 p.2 p.2 k) := by
    rw [he,he]; exact (hm heps).2.1 k
  have uniq (k : ℝ) (hk : SpectralEnergy.logEnergy (diagonalLift p.1 2 p.2 p.2 k) =
      SpectralEnergy.logEnergy (diagonalLift p.1 2 p.2 p.2 (g p))) : k = g p := by
    rw [he,he] at hk
    exact ((hm heps).2.2.1 _).1 hk
  have minR (k : ℝ) : SPDDistance.radius (diagonalLift p.1 2 p.2 p.2 (g p)) ≤
      SPDDistance.radius (diagonalLift p.1 2 p.2 p.2 k) := Real.sqrt_le_sqrt (by linarith [minE k])
  obtain ⟨_,C,z,hpow,_,hlen,hmin⟩ := minimizing_power hp (by norm_num) minR
  have hG := diagonalLift_posDef p.1 2 p.2 p.2 (g p) hp (by norm_num)
  have hc : IsMinimizer C := ⟨hmin,fun t ht => (projected_power_constant_speed hG C.val z.property.1 hpow hlen ht).trans hlen.symm⟩
  refine ⟨C,hc,?_⟩
  intro P hmP
  obtain ⟨hsk, hP⟩ := minimizer_lift_eq hp (by norm_num) minE uniq P hmP
  refine ⟨?_,?_⟩
  · intro t ht
    have hC := congrFun hpow t
    rw [← recover_coordinates P.val (P.val.horizontalGauge 0 0) t,← recover_coordinates C.val z.val t]
    rw [hP t ht,hC]
  · rw [minimizer_midpoint_sq hp (by norm_num) P hmP,hsk]

end
end GaussianEndpoint.FisherDistance
