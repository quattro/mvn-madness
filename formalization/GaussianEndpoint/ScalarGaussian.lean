import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The Fisher distance and an elementary constant-speed minimizer for arbitrary
univariate normals, by calibration in coordinates x = μ / √2 and y = σ. -/
namespace GaussianEndpoint.ScalarGaussian
open Real MeasureTheory
open scoped Interval
noncomputable section

structure Point where
  mean : ℝ
  sd : ℝ
  positive : 0 < sd

def Point.x (p : Point) := p.mean / √2

structure Curve where
  x : ℝ → ℝ
  y : ℝ → ℝ
  hx : ContDiff ℝ 1 x
  hy : ContDiff ℝ 1 y
  positive : ∀ t, 0 < y t

/-- Any C¹ physical mean and standard deviation yield a curve. -/
def Curve.ofMeanSD (μ σ : ℝ → ℝ) (hμ : ContDiff ℝ 1 μ) (hσ : ContDiff ℝ 1 σ)
    (hp : ∀ t, 0 < σ t) : Curve :=
  ⟨fun t => μ t / √2,σ,hμ.div_const _,hσ,hp⟩

def Curve.joins (C : Curve) (p q : Point) : Prop :=
  C.x 0=p.x ∧ C.y 0=p.sd ∧ C.x 1=q.x ∧ C.y 1=q.sd

def Curve.speed (C : Curve) (t : ℝ) :=
  √2 * (√((deriv C.x t)^2+(deriv C.y t)^2) / C.y t)

def Curve.length (C : Curve) := ∫ t in (0:ℝ)..1, C.speed t

theorem Curve.speed_sq (C : Curve) (t : ℝ) :
    C.speed t ^2 = (deriv (fun s => √2*C.x s) t / C.y t)^2 + 2*(deriv C.y t / C.y t)^2 := by
  have hd := (((C.hx.differentiable (by simp)) t).hasDerivAt.const_mul (√2)).deriv
  simp only [Curve.speed, hd, mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ deriv C.x t ^ 2 + deriv C.y t ^2)]
  ring

theorem Curve.speed_sq_ofMeanSD (μ σ : ℝ → ℝ) (hμ : ContDiff ℝ 1 μ) (hσ : ContDiff ℝ 1 σ)
    (hp : ∀ t, 0 < σ t) (t : ℝ) :
    (Curve.ofMeanSD μ σ hμ hσ hp).speed t ^2 =
      (deriv μ t / σ t)^2 + 2*(deriv σ t / σ t)^2 := by
  rw [Curve.speed_sq]
  have h : (fun s => √2 * (μ s / √2)) = μ := funext fun s => by field_simp
  change (deriv (fun s => √2*(μ s/√2)) t / σ t)^2 + _ = _
  rw [h]
  rfl

private theorem unscaled_cont (C : Curve) :
    Continuous (fun t => √((deriv C.x t)^2+(deriv C.y t)^2)/C.y t) :=
  ((C.hx.continuous_deriv_one.pow 2).add (C.hy.continuous_deriv_one.pow 2)).sqrt.div C.hy.continuous
    (fun t => (C.positive t).ne')

private theorem calibration (C : Curve) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (bound : ∀ t, |deriv f t| ≤ √((deriv C.x t)^2+(deriv C.y t)^2)/C.y t) :
    √2 * |f 1-f 0| ≤ C.length := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => (hf.differentiable (by simp) t).hasDerivAt) (hf.continuous_deriv_one.intervalIntegrable _ _)
  unfold Curve.length Curve.speed
  rw [intervalIntegral.integral_const_mul, ← hFTC]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∫ t in (0:ℝ)..1, |deriv f t| := by
      simpa [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm
        (f := deriv f) (a := (0:ℝ)) (b := 1) zero_le_one)
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one
      (hf.continuous_deriv_one.abs.intervalIntegrable _ _) ((unscaled_cont C).intervalIntegrable _ _)
      (fun t _ => bound t)

private lemma vertical_lower (C : Curve) : √2 * |log (C.y 1)-log (C.y 0)| ≤ C.length := by
  apply calibration C (f := fun t => log (C.y t)) (C.hy.log fun t => (C.positive t).ne')
  intro t
  rw [((C.hy.differentiable (by simp) t).hasDerivAt.log (C.positive t).ne').deriv,
    abs_div, abs_of_pos (C.positive t)]
  apply div_le_div_of_nonneg_right _ (C.positive t).le
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (deriv C.x t)])

private def coord (c x y : ℝ) := arsinh ((x-c)/y)

private lemma circle_lower (C : Curve) (c : ℝ) :
    √2 * |coord c (C.x 1) (C.y 1)-coord c (C.x 0) (C.y 0)| ≤ C.length := by
  have g : ContDiff ℝ 1 (fun t => (C.x t-c)/C.y t) := (C.hx.sub contDiff_const).div C.hy (fun t => (C.positive t).ne')
  apply calibration C (f := fun t => coord c (C.x t) (C.y t)) (Real.contDiff_arsinh.comp g)
  intro t
  let X := C.x t-c
  let Y := C.y t
  let a := deriv C.x t
  let b := deriv C.y t
  have hy : 0 < Y := C.positive t
  have hg := ((((C.hx.differentiable (by simp) t).hasDerivAt.sub_const c).div
    (C.hy.differentiable (by simp) t).hasDerivAt hy.ne').arsinh).deriv
  change |deriv (fun t => arsinh ((C.x t-c)/C.y t)) t| ≤ _
  change deriv (fun z => arsinh ((C.x z-c)/C.y z)) t = (√(1+(X/Y)^2))⁻¹*((a*Y-X*b)/Y^2) at hg
  rw [hg]
  change |(√(1+(X/Y)^2))⁻¹*((a*Y-X*b)/Y^2)| ≤ √(a^2+b^2)/Y
  let r := √(1+(X/Y)^2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r^2=1+(X/Y)^2 := Real.sq_sqrt (by positivity)
  have hs : (√(a^2+b^2))^2=a^2+b^2 := Real.sq_sqrt (by positivity)
  have leq : ((a*Y-X*b)/Y^2)^2 ≤ (r*(√(a^2+b^2)/Y))^2 := by
    rw [mul_pow, div_pow, div_pow, hr2,hs,div_pow]
    field_simp
    nlinarith [sq_nonneg (a*X+b*Y)]
  have h := (abs_le_of_sq_le_sq leq (by positivity : 0 ≤ r * (√(a^2+b^2)/Y)))
  rw [abs_mul,abs_inv,abs_of_pos hr]
  change r⁻¹ * _ ≤ _
  calc
    _ ≤ r⁻¹ *(r*(√(a^2+b^2)/Y)) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
    _ = _ := by field_simp

/-- The Fisher distance in the physical endpoint coordinates. -/
def distance (p q : Point) := √2 * arcosh (1+
  ((q.mean-p.mean)^2+2*(q.sd-p.sd)^2)/(4*p.sd*q.sd))

private theorem distance_coords (p q : Point) : distance p q =
    √2 * arcosh (1+((q.x-p.x)^2+(q.sd-p.sd)^2)/(2*p.sd*q.sd)) := by
  unfold distance Point.x
  congr 2
  rw [← sub_div,div_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]
  ring

private def affine (u v t : ℝ) := u+(v-u)*t

private theorem affine_deriv (u v t : ℝ) : HasDerivAt (affine u v) (v-u) t := by
  apply (((hasDerivAt_id t).const_mul (v-u)).const_add u).congr_deriv
  ring

private def vertical (x u v : ℝ) : Curve where
  x _ := x
  y t := exp (affine u v t)
  hx := contDiff_const
  hy := by unfold affine; fun_prop
  positive t := Real.exp_pos _

private theorem vertical_speed (x u v t : ℝ) :
    (vertical x u v).speed t = √2 * |v-u| := by
  have hd := ((affine_deriv u v t).exp).deriv
  simp only [Curve.speed, vertical, deriv_const', hd, zero_pow (by decide : 2 ≠ 0),
    zero_add, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  field_simp

private def circle (c r u v : ℝ) (hr : 0 < r) : Curve where
  x t := c+r*(Real.sinh (affine u v t)/Real.cosh (affine u v t))
  y t := r/Real.cosh (affine u v t)
  hx := by unfold affine; fun_prop (disch := intro t; exact (Real.cosh_pos _).ne')
  hy := by unfold affine; fun_prop (disch := intro t; exact (Real.cosh_pos _).ne')
  positive _ := div_pos hr (Real.cosh_pos _)

private theorem circle_speed (c r u v t : ℝ) (hr : 0 < r) :
    (circle c r u v hr).speed t = √2 * |v-u| := by
  let h := affine u v t
  have H := affine_deriv u v t
  have hn : cosh h ≠ 0 := (Real.cosh_pos _).ne'
  have HH := Real.cosh_sq_sub_sinh_sq h
  have dx := (((H.sinh.div H.cosh hn).const_mul r).const_add c).deriv
  have dy := ((hasDerivAt_const t r).div H.cosh hn).deriv
  change deriv (fun z => c+r*(sinh (affine u v z)/cosh (affine u v z))) t =
    r*((cosh h*(v-u)*cosh h-sinh h*(sinh h*(v-u)))/cosh h^2) at dx
  change deriv (fun z => r/cosh (affine u v z)) t = (0*cosh h-r*(sinh h*(v-u)))/cosh h^2 at dy
  unfold Curve.speed
  simp only [circle, dx, dy]
  congr 1
  apply (div_eq_iff (div_pos hr (Real.cosh_pos _)).ne').mpr
  apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
  rw [← sq]
  symm
  change (|v-u| *(r/cosh h))^2 = (r*((cosh h*(v-u)*cosh h-sinh h*(sinh h*(v-u)))/cosh h^2))^2+
    ((0*cosh h-r*(sinh h*(v-u)))/cosh h^2)^2
  rw [mul_pow, sq_abs]
  field_simp
  grobner

private def center (p q : Point) := (q.x^2+q.sd^2-p.x^2-p.sd^2)/(2*(q.x-p.x))
private def radius (c : ℝ) (p : Point) := √((p.x-c)^2+p.sd^2)

private theorem radius_pos (c : ℝ) (p : Point) : 0 < radius c p := by
  unfold radius
  have := p.positive
  positivity

/-- Vertical exponential or a hyperbolic parametrization of the orthogonal
semicircle, according to whether the two means agree. -/
def geodesic (p q : Point) : Curve :=
  if p.x=q.x then vertical p.x (log p.sd) (log q.sd)
  else
    let c := center p q
    circle c (radius c p) (coord c p.x p.sd) (coord c q.x q.sd) (radius_pos c p)

private lemma radius_eq {p q : Point} (hne : p.x ≠ q.x) :
    (q.x-center p q)^2+q.sd^2 = (p.x-center p q)^2+p.sd^2 := by
  have h := sub_ne_zero.mpr hne.symm
  unfold center
  field_simp
  ring

private lemma coord_cosh (c r x y : ℝ) (hy : 0 < y) (hr : 0 < r)
    (eqn : (x-c)^2+y^2 = r^2) : cosh (coord c x y) = r/y := by
  rw [coord,cosh_arsinh]
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos hr hy)).mpr
  field_simp
  nlinarith

private theorem circle_ends (c r x₀ y₀ x₁ y₁ : ℝ) (hr : 0 < r) (h₀ : 0 < y₀) (h₁ : 0 < y₁)
    (e₀ : (x₀-c)^2+y₀^2=r^2) (e₁ : (x₁-c)^2+y₁^2=r^2) :
    let C := circle c r (coord c x₀ y₀) (coord c x₁ y₁) hr
    C.x 0=x₀ ∧ C.y 0=y₀ ∧ C.x 1=x₁ ∧ C.y 1=y₁ := by
  have f (x y : ℝ) (hy : 0 < y) (eqn : (x-c)^2+y^2=r^2) :
      c+r*(sinh (coord c x y)/cosh (coord c x y))=x ∧ r/cosh (coord c x y)=y := by
    rw [coord_cosh c r x y hy hr eqn]
    simp only [coord,sinh_arsinh]
    constructor
    · field_simp
      ring
    · field_simp
  obtain ⟨a,b⟩ := f x₀ y₀ h₀ e₀
  obtain ⟨d,e⟩ := f x₁ y₁ h₁ e₁
  simpa [circle, affine] using And.intro a ⟨b,d,e⟩

private theorem circle_dist (p q : Point) (c r : ℝ) (hr : 0 < r)
    (e₀ : (p.x-c)^2+p.sd^2=r^2) (e₁ : (q.x-c)^2+q.sd^2=r^2) :
    distance p q = √2 * |coord c q.x q.sd-coord c p.x p.sd| := by
  rw [distance_coords]
  congr 1
  rw [← Real.arcosh_cosh (abs_nonneg _), Real.cosh_abs, Real.cosh_sub,
    coord_cosh c r _ _ q.positive hr e₁, coord_cosh c r _ _ p.positive hr e₀]
  simp only [coord,Real.sinh_arsinh]
  congr 1
  field_simp [p.positive.ne',q.positive.ne']
  nlinarith

private theorem vertical_dist (p q : Point) (h : p.x=q.x) :
    distance p q = √2 * |log q.sd-log p.sd| := by
  rw [distance_coords,h,← Real.arcosh_cosh (abs_nonneg (log q.sd-log p.sd)),Real.cosh_abs,
    Real.cosh_eq,Real.exp_neg,Real.exp_sub,Real.exp_log q.positive,Real.exp_log p.positive]
  congr 2
  field_simp [p.positive.ne',q.positive.ne']
  ring

/-- The elementary path joins the given normals, has constant Fisher speed,
and realizes the minimum over all C¹ curves with these endpoints. -/
theorem geodesic_minimizes (p q : Point) :
    (geodesic p q).joins p q ∧ (∀ t, (geodesic p q).speed t=distance p q) ∧
    (geodesic p q).length=distance p q ∧ ∀ C : Curve, C.joins p q → distance p q ≤ C.length := by
  have main : (geodesic p q).joins p q ∧ (∀ t, (geodesic p q).speed t=distance p q) ∧
      ∀ C : Curve, C.joins p q → distance p q ≤ C.length := by
    by_cases h : p.x=q.x
    · rw [geodesic,ite_eq_left h,vertical_dist p q h]
      refine ⟨?_,fun t => vertical_speed _ _ _ t,?_⟩
      · simp only [Curve.joins,vertical,affine,mul_zero,add_zero,Real.exp_log p.positive,mul_one,
          add_sub_cancel,Real.exp_log q.positive,true_and,and_true]
        exact h
      · intro C hc
        obtain ⟨_,a,_,b⟩ := hc
        simpa [a,b] using vertical_lower C
    · let c := center p q
      let r := radius c p
      have hr := radius_pos c p
      have e₀ : (p.x-c)^2+p.sd^2 = r^2 := (Real.sq_sqrt (by positivity)).symm
      have e₁ := (radius_eq h).trans e₀
      rw [geodesic,ite_eq_right h,circle_dist p q c r hr e₀ e₁]
      exact ⟨circle_ends _ _ _ _ _ _ hr p.positive q.positive e₀ e₁,
        fun t => circle_speed _ _ _ _ t _,fun C ⟨a,b,d,e⟩ => by simpa only [a,b,d,e] using circle_lower C c⟩
  refine ⟨main.1,main.2.1,?_,main.2.2⟩
  simp only [Curve.length,main.2.1,intervalIntegral.integral_const,sub_zero,one_smul]

/-- Length accumulated between any two ordered parameter values. -/
theorem geodesic_arc (p q : Point) (a b : ℝ) :
    (∫ t in a..b, (geodesic p q).speed t) = (b-a)*distance p q := by
  simp only [(geodesic_minimizes p q).2.1,intervalIntegral.integral_const,smul_eq_mul]

/-- The closed formula agrees with the Gaussian path-length infimum. -/
theorem path_distance_eq (p q : Point) :
    (⨅ C : {C : Curve // C.joins p q}, ENNReal.ofReal C.val.length) =
      ENNReal.ofReal (distance p q) := by
  obtain ⟨he,_,hl,hm⟩ := geodesic_minimizes p q
  apply le_antisymm
  · exact (iInf_le (fun C : {C : Curve // C.joins p q} => ENNReal.ofReal C.val.length)
      ⟨geodesic p q,he⟩).trans_eq (congrArg ENNReal.ofReal hl)
  · exact le_iInf fun C => ENNReal.ofReal_le_ofReal (hm C.val C.property)

theorem distance_pos {p q : Point} (h : p ≠ q) : 0 < distance p q := by
  have different : q.mean-p.mean ≠ 0 ∨ q.sd-p.sd ≠ 0 := by
    by_contra! eqs
    obtain ⟨hm,hs⟩ := eqs
    have m := sub_eq_zero.mp hm
    have s := sub_eq_zero.mp hs
    cases p
    cases q
    simp_all
  have hnum : 0 < (q.mean-p.mean)^2+2*(q.sd-p.sd)^2 := by
    rcases different with m|s <;> positivity
  apply mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.arcosh_pos ?_)
  exact lt_add_of_pos_right _ (div_pos hnum (mul_pos (mul_pos (by norm_num) p.positive) q.positive))

theorem geodesic_absolute_arc {p q : Point} (h : p ≠ q) (s : ℝ) :
    (∫ t in (0:ℝ)..s/distance p q, (geodesic p q).speed t) = s := by
  rw [geodesic_arc,sub_zero,div_mul_cancel₀ _ (distance_pos h).ne']

theorem geodesic_self (p : Point) (t : ℝ) :
    (geodesic p p).x t = p.x ∧ (geodesic p p).y t = p.sd :=
  by simp [geodesic,vertical,affine,Real.exp_log p.positive]

end
end GaussianEndpoint.ScalarGaussian
