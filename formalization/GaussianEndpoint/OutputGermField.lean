import GaussianEndpoint.OutputCoordinates
import GaussianEndpoint.EndpointMidpoint
import Mathlib.Order.Filter.FilterProduct

/-! A field of pointwise real or complex values along a refinement of the
punctured-neighborhood filter. Arbitrary choices of paths and their hidden
coordinates have values here, even without meromorphic dependence on the
endpoint. The meromorphic germ field embeds faithfully. -/
namespace GaussianEndpoint.OutputGermField
open MeromorphicGerm Filter
open scoped Topology
noncomputable section

abbrev pointFilter (a : ℝ) := Ultrafilter.of (𝓝[≠] a)
abbrev Value (a : ℝ) := Germ ((pointFilter a : Ultrafilter ℝ) : Filter ℝ) ℂ

private def restrictHom (a : ℝ) : Ambient a →+* Value a where
  toFun x := x.compTendsto id (Ultrafilter.of_le _)
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := Germ.inductionOn₂ x y fun _ _ => rfl
  map_mul' x y := Germ.inductionOn₂ x y fun _ _ => rfl

def meromorphicMap (a : ℝ) : At a →+* Value a := (restrictHom a).comp (ring a).subtype

def realValue (a : ℝ) (f : ℝ → ℝ) : Value a := Germ.ofFun (fun t => (f t : ℂ))

theorem represents (a : ℝ) (F : IntermediateField (RationalParameter a) (At a)) {f : ℝ → ℝ}
    (h : RepresentsIn (F.restrictScalars ℂ) f) :
    ∃ x : F, meromorphicMap a (x : At a) = realValue a f := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨⟨x,hx⟩,congrArg (restrictHom a) he⟩

theorem realValue_eq {a : ℝ} {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 a] g) :
    realValue a f = realValue a g := Germ.coe_eq.mpr
      ((h.filter_mono ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)).mono
        fun _ he => congrArg Complex.ofReal he)

theorem realValue_ne_zero {a : ℝ} {f : ℝ → ℝ} (h : ∀ᶠ t in 𝓝 a, f t ≠ 0) :
    realValue a f ≠ 0 := by
  intro hz
  have h₁ : ∀ᶠ t in ((pointFilter a : Ultrafilter ℝ) : Filter ℝ), f t ≠ 0 :=
    h.filter_mono ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)
  obtain ⟨t,ht,hz'⟩ := (h₁.and (Germ.coe_eq.mp hz)).exists
  exact ht (Complex.ofReal_eq_zero.mp hz')

abbrev Mat (K : Type*) := Matrix (Fin 5) (Fin 5) K

def matrixValue (a : ℝ) (A : ℝ → Mat ℝ) : Mat (Value a) :=
  fun i j => realValue a (fun t => A t i j)

theorem matrixValue_eq {a : ℝ} {A B : ℝ → Mat ℝ} (h : A =ᶠ[𝓝 a] B) :
    matrixValue a A = matrixValue a B := by
  ext i j
  exact realValue_eq (h.mono fun t ht => congrFun (congrFun ht i) j)

theorem matrixValue_mul (a : ℝ) (A B : ℝ → Mat ℝ) :
    matrixValue a (fun t => A t * B t) = matrixValue a A * matrixValue a B := by
  ext i j
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro t
  change (((∑ k, A t i k * B t k j) : ℝ) : ℂ) = _
  simp [Fin.sum_univ_succ]

theorem matrixValue_lift (a : ℝ) (p q r A b c u v w : ℝ → ℝ) :
    matrixValue a (fun t => lift (p t) (q t) (r t) (A t) (b t) (c t) (u t) (v t) (w t)) =
      lift (realValue a p) (realValue a q) (realValue a r) (realValue a A) (realValue a b)
        (realValue a c) (realValue a u) (realValue a v) (realValue a w) := by
  simp only [lift,matrixValue_mul]
  congr 1
  · congr 1
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Germ.coe_eq.mpr <;> apply Eventually.of_forall <;>
        intro t <;> simp [liftFactor]
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Germ.coe_eq.mpr <;> apply Eventually.of_forall <;>
      intro t <;> simp [Matrix.transpose_apply,liftFactor]

instance {a : ℝ} (F : IntermediateField (RationalParameter a) (At a)) : Algebra F (Value a) :=
  ((meromorphicMap a).comp (algebraMap F (At a))).toAlgebra

def germAlgHom {a : ℝ} (F : IntermediateField (RationalParameter a) (At a)) :
    At a →ₐ[F] Value a :=
  { meromorphicMap a with commutes' := fun _ => rfl }

theorem transcendental_realValue {a : ℝ} {F : IntermediateField (RationalParameter a) (At a)}
    {f : ℝ → ℝ} {hf : AnalyticAt ℝ f a} (ht : Transcendental F (ofReal f hf)) :
    Transcendental F (realValue a f) :=
  fun h => ht ((isAlgebraic_algHom_iff (germAlgHom F) (germAlgHom F).injective).mp h)

theorem target_value {a : ℝ} (e : ℝ) (F : IntermediateField (RationalParameter a) (At a))
    (w : ℝ → ℝ) :
    matrixValue a (fun t => diagonalLift t 2 e e (w t)) = (targetGerm e F).liftOver (realValue a w) := by
  unfold diagonalLift
  rw [matrixValue_lift]
  let t := algebraMap (RationalParameter a) F (IntermediateField.AdjoinSimple.gen ℂ (coordinate a))
  have hinv : realValue a (fun t : ℝ => t⁻¹) = algebraMap F (Value a) t⁻¹ := by
    rw [map_inv₀]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun x => Complex.ofReal_inv x
  have hi2 : realValue a (fun _ : ℝ => (2:ℝ)⁻¹) = algebraMap F (Value a) (2: F)⁻¹ := by
    rw [map_inv₀,map_ofNat]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun x => by norm_num
  change lift _ _ _ _ _ _ _ _ _ = lift (algebraMap F (Value a) t⁻¹) _ (algebraMap F (Value a) (2:F)⁻¹) _ _ _ _ _ _
  rw [hinv,hi2]
  congr 1

theorem gaussian_value {a : ℝ} {F : IntermediateField (RationalParameter a) (At a)}
    {C : ℝ → HorizontalMetric.GaussianCurve} {s : ℝ → ℝ} (rep : RepresentedGaussian F C s) :
    ∃ m : Midpoint.Coordinates F, m.p^2 + m.q^2 ≠ 0 ∧
      (∀ z : ℝ → ℝ, matrixValue a (fun t => (C t).matrixLift (fun _ => z t) (s t)) =
        m.liftOver (realValue a z)) ∧
      algebraMap F (Value a) m.p = realValue a (fun t => (C t).p (s t)) := by
  obtain ⟨hp,hq,hr⟩ := rep.precision
  obtain ⟨P,eP⟩ := represents a F hp
  obtain ⟨Q,eQ⟩ := represents a F hq
  obtain ⟨R,eR⟩ := represents a F hr
  obtain ⟨A,eA⟩ := represents a F rep.covA
  obtain ⟨B,eB⟩ := represents a F rep.covB
  obtain ⟨D,eD⟩ := represents a F rep.covC
  obtain ⟨U,eU⟩ := represents a F rep.meanU
  obtain ⟨V,eV⟩ := represents a F rep.meanV
  let m : Midpoint.Coordinates F := ⟨P,Q,R,A,B,D,U,V⟩
  refine ⟨m,?_,?_,eP⟩
  · intro hz
    have he := congrArg (algebraMap F (Value a)) (show P^2+Q^2=0 from hz)
    simp only [map_add,map_pow,map_zero] at he
    change (meromorphicMap a P)^2 + (meromorphicMap a Q)^2 = 0 at he
    rw [eP,eQ] at he
    have nz := realValue_ne_zero (a := a) (f := fun t => (C t).p (s t)^2 + (C t).q (s t)^2)
      (Eventually.of_forall fun t => (Midpoint.leading_pos ((C t).positive (s t) |>.diag_pos (i := 0)) _).ne')
    apply nz
    trans realValue a (fun t => (C t).p (s t))^2 + realValue a (fun t => (C t).q (s t))^2
    · apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun t => by push_cast; rfl
    · exact he
  · intro z
    unfold HorizontalMetric.GaussianCurve.matrixLift
    rw [matrixValue_lift]
    unfold Midpoint.Coordinates.liftOver
    change _ = lift (meromorphicMap a P) (meromorphicMap a Q) (meromorphicMap a R)
      (meromorphicMap a A) (meromorphicMap a B) (meromorphicMap a D)
      (meromorphicMap a U) (meromorphicMap a V) _
    rw [eP,eQ,eR,eA,eB,eD,eU,eV]

end
end GaussianEndpoint.OutputGermField
