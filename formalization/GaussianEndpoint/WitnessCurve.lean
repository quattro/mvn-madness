import GaussianEndpoint.Parameter
import GaussianEndpoint.GermArithmetic
import GaussianEndpoint.BranchGerms
import GaussianEndpoint.SpectralEnergy

/-! Spectral curve of the actual analytic endpoint branch in the algebraic
extension of the rational parameter field. -/

namespace GaussianEndpoint.MeromorphicGerm
open Filter IntermediateField
open scoped Topology
noncomputable section

theorem coordinate_mem_coefficients (a : ℝ) :
    RepresentsIn (Coefficients a) (fun t => t) := by
  apply RepresentsIn.of_mem (hf := analyticAt_id)
  let t := AdjoinSimple.gen ℂ (coordinate a)
  exact mem_algebraicClosure_iff'.2 (isIntegral_algebraMap (x := t))

theorem sqrt_coordinate_mem_coefficients {a : ℝ} (ha : 0 < a) :
    RepresentsIn (Coefficients a) (fun t => Real.sqrt (2*t)) := by
  have hroot : AnalyticAt ℝ (fun t : ℝ => Real.sqrt (2*t)) a :=
    ((contDiffAt_const.mul contDiffAt_id).sqrt (show (2 : ℝ)*a ≠ 0 by positivity)).analyticAt
  apply RepresentsIn.of_mem (hf := hroot)
  apply mem_algebraicClosure_iff'.2
  apply IsIntegral.of_pow (n := 2) (by decide)
  let t := AdjoinSimple.gen ℂ (coordinate a)
  have he : ofReal _ hroot ^ 2 = algebraMap (RationalParameter a) (At a) (2*t) := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    have hp : ∀ᶠ t : ℝ in 𝓝 a, 0 < t := lt_mem_nhds ha
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with x hx
    change (Real.sqrt (2*x) : ℂ)^2 = 2 * (x : ℂ)
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 2*x by positivity)
  rw [he]
  exact isIntegral_algebraMap

end
end GaussianEndpoint.MeromorphicGerm

namespace GaussianEndpoint.BranchGerms
open Filter MeromorphicGerm Stationarity
open scoped Topology
noncomputable section

/-- Coefficients of the sum and product regarded as quadratic polynomials in
the gauge. The odd term of the product is nonzero on a nonzero-mean slice. -/
def Data.HasSpectralCurve {g a e} (d : Data g a e) : Prop :=
  ∃ s₀ s₂ p₀ p₁ p₂ : Coefficients a, s₂ ≠ 0 ∧ p₁ ≠ 0 ∧ p₂ ≠ 0 ∧
    (d.X+d.X⁻¹)+(d.Y+d.Y⁻¹) = (s₀ : At a) + (s₂ : At a)*d.w^2 ∧
    (d.X+d.X⁻¹)*(d.Y+d.Y⁻¹) = (p₀ : At a) + (p₁ : At a)*d.w + (p₂ : At a)*d.w^2

private theorem ofReal_inv_eq {a : ℝ} {f : ℝ → ℝ} (hf : AnalyticAt ℝ f a) (hn : f a ≠ 0) :
    (ofReal f hf)⁻¹ = ofReal (fun t => (f t)⁻¹) (hf.inv hn) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [(hf.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with t ht
  change (((f t)⁻¹ : ℝ) : ℂ) * (f t : ℂ) = 1
  exact_mod_cast inv_mul_cancel₀ ht

theorem Data.spectral_curve {g a e} (d : Data g a e) (ha : 2 < a) (he : e ≠ 0)
    (reg : ∀ᶠ t in 𝓝 a, 2 < lowRoot t e (g (t,e)) ∧
      lowRoot t e (g (t,e)) < highRoot t e (g (t,e))) : d.HasSpectralCurve := by
  let q (t : ℝ) := (Real.sqrt (2*t))⁻¹
  let b := e^2/2
  let s₀ (t : ℝ) := ((3+b)*(t+1)+3*b)*q t
  let p₂ (t : ℝ) := t⁻¹ + 1/2
  let p₁ (t : ℝ) := e^2 * (t⁻¹-1/2)
  let p₀ (t : ℝ) := (t + (2+2*e^2)) + ((1+b)^2+b^2)*p₂ t
  have apos : 0 < a := by linarith
  have hq : AnalyticAt ℝ q a :=
    (((contDiffAt_const.mul contDiffAt_id).sqrt (show (2 : ℝ)*a ≠ 0 by positivity)).inv
      (show Real.sqrt (2*a) ≠ 0 by positivity)).analyticAt
  have hs₀ : AnalyticAt ℝ s₀ a := (analyticAt_const.mul (analyticAt_id.add analyticAt_const)
    |>.add analyticAt_const).mul hq
  have hp₂ : AnalyticAt ℝ p₂ a := (analyticAt_id.inv apos.ne').add analyticAt_const
  have hp₁ : AnalyticAt ℝ p₁ a := analyticAt_const.mul ((analyticAt_id.inv apos.ne').sub analyticAt_const)
  have hp₀ : AnalyticAt ℝ p₀ a := (analyticAt_id.add analyticAt_const).add (analyticAt_const.mul hp₂)
  let B := Coefficients a
  have tB := coordinate_mem_coefficients a
  have cB (c : ℝ) := RepresentsIn.const B c
  have qB : RepresentsIn B q := (sqrt_coordinate_mem_coefficients apos).inv
  have s₀B : RepresentsIn B s₀ :=
    (((cB (3+b)).mul (tB.add (cB 1))).add (cB (3*b))).mul qB
  have p₂B : RepresentsIn B p₂ := tB.inv.add (cB (1/2))
  have p₁B : RepresentsIn B p₁ := (cB (e^2)).mul (tB.inv.sub (cB (1/2)))
  have p₀B : RepresentsIn B p₀ :=
    (tB.add (cB (2+2*e^2))).add ((cB ((1+b)^2+b^2)).mul p₂B)
  refine ⟨⟨_,s₀B.mem hs₀⟩,⟨_,qB.mem hq⟩,⟨_,p₀B.mem hp₀⟩,⟨_,p₁B.mem hp₁⟩,⟨_,p₂B.mem hp₂⟩,?_,?_,?_,?_⟩
  · exact fun h => ofReal_ne_zero hq (by dsimp [q]; positivity) (congrArg Subtype.val h)
  · have h : a⁻¹ < 1/2 := by rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) ha
    exact fun hz => ofReal_ne_zero hp₁ (mul_ne_zero (pow_ne_zero _ he) (sub_ne_zero.mpr h.ne))
      (congrArg Subtype.val hz)
  · exact fun h => ofReal_ne_zero hp₂ (by dsimp [p₂]; positivity) (congrArg Subtype.val h)
  have r₀ := reg.self_of_nhds
  have nx : branchX g e a ≠ 0 := (spectralArgument_pos (r₀.1.trans r₀.2)).ne'
  have ny : branchY g e a ≠ 0 := (spectralArgument_pos r₀.1).ne'
  unfold Data.X Data.Y Data.w
  rw [ofReal_inv_eq d.argX nx, ofReal_inv_eq d.argY ny]
  have vi := reg.mono fun t ⟨hy,hxy⟩ =>
    And.intro (SpectralEnergy.spectralArgument_reciprocal (hy.trans hxy)).2
      (And.intro (SpectralEnergy.spectralArgument_reciprocal hy).2 (SpectralEnergy.witness_roots hxy))
  constructor
  · apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [vi.filter_mono nhdsWithin_le_nhds] with t ht
    change ((branchX g e t : ℂ) + ((branchX g e t)⁻¹ : ℝ)) +
      ((branchY g e t : ℂ) + ((branchY g e t)⁻¹ : ℝ)) =
      (s₀ t : ℂ) + (q t : ℂ)*(g (t,e) : ℂ)^2
    norm_cast
    rw [show branchX g e t + (branchX g e t)⁻¹ = _ from ht.1,
      show branchY g e t + (branchY g e t)⁻¹ = _ from ht.2.1,ht.2.2.1]
    dsimp [Stationarity.spectralSum,s₀,b,q]
    ring
  · apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [vi.filter_mono nhdsWithin_le_nhds] with t ht
    change ((branchX g e t : ℂ) + ((branchX g e t)⁻¹ : ℝ)) *
      ((branchY g e t : ℂ) + ((branchY g e t)⁻¹ : ℝ)) =
      (p₀ t : ℂ) + (p₁ t : ℂ)*(g (t,e) : ℂ) + (p₂ t : ℂ)*(g (t,e) : ℂ)^2
    norm_cast
    rw [show branchX g e t + (branchX g e t)⁻¹ = _ from ht.1,
      show branchY g e t + (branchY g e t)⁻¹ = _ from ht.2.1,ht.2.2.2]
    dsimp [Stationarity.spectralProduct,p₀,p₁,p₂,b]
    ring

theorem eventually_spectral_curve :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), ∀ (g : (ℝ × ℝ) → ℝ) (d : Data g p.1 p.2),
      p.2 ≠ 0 → d.HasSpectralCurve := by
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 2 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  filter_upwards [ha, eventually_regular.eventually_nhds] with p hp hreg g d he
  apply d.spectral_curve hp he
  have sl : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  filter_upwards [sl.tendsto.eventually hreg] with t ht
  obtain ⟨hy,hy',hx'⟩ := ht (g (t,p.2))
  exact ⟨hy,hy'.trans hx'⟩

end
end GaussianEndpoint.BranchGerms
