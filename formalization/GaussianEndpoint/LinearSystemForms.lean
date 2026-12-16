import GaussianEndpoint.InvariantForms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The horizontal forms supplied by a fundamental matrix for a linear
differential system. All differentials are relative to the coefficient field. -/
namespace GaussianEndpoint.LinearSystemForms
open IntermediateField KaehlerDifferential
open scoped Differential
noncomputable section

variable {k K n : Type*} [Field k] [Field K] [Algebra k K] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem leibniz_matrix {R : Type*} [CommRing R] [Algebra R K]
    (δ : Derivation R K K) (A B : Matrix n n K) :
    (A*B).map δ = A.map δ * B + A * B.map δ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  simp only [add_comm (∑ x, A i x * δ (B x j))]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

/-- Entry (i,j) of the relative Maurer–Cartan form Y⁻¹ dY. -/
def form (Y : Matrix n n K) (i j : n) : Ω[K⁄k] :=
  ∑ l, (Y⁻¹ i l) • D k K (Y l j)

private theorem eval_form (Y : Matrix n n K) (i j : n) (f : Ω[K⁄k] →ₗ[K] K) :
    f (form Y i j) = (Y⁻¹ * Y.map (f.compDer (D k K))) i j := by
  simp [form, Matrix.mul_apply, smul_eq_mul]

variable [Differential k] [Differential K] [DifferentialAlgebra k K]

/-- For Y' = A Y with A defined over k, each entry of Y⁻¹ dY is horizontal.
This applies even when there are algebraic relations among the entries of Y. -/
theorem horizontal (A : Matrix n n k) (Y : Matrix n n K) (hY : IsUnit Y.det)
    (eqn : Y.map (fun z => z′) = A.map (algebraMap k K) * Y) (i j : n) :
    IsHorizontal (form Y i j : Ω[K⁄k]) := by
  classical
  intro f
  let δ := f.compDer (D k K)
  let D₀ := (Differential.deriv : Derivation ℤ K K)
  let A₀ := A.map (algebraMap k K)
  have hY' : Y.map D₀ = A₀*Y := eqn
  have h1 : (1 : Matrix n n K).map D₀ = 0 := by
    ext i j
    simp [Matrix.one_apply, apply_ite D₀]
  have hInv0 := leibniz_matrix D₀ Y⁻¹ Y
  rw [Matrix.nonsing_inv_mul _ hY,h1,hY',← Matrix.mul_assoc,← Matrix.add_mul] at hInv0
  have hInv := congrArg (fun M : Matrix n n K => M*Y⁻¹) hInv0
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hY,mul_one,zero_mul] at hInv
  have hi : Y⁻¹.map D₀ = -(Y⁻¹ * A₀) := eq_neg_of_add_eq_zero_left hInv.symm
  have hA : A₀.map δ = 0 := by ext i j; exact δ.map_algebraMap _
  have hδ := congrArg (fun M : Matrix n n K => M.map δ) hY'
  rw [leibniz_matrix,hA,zero_mul,zero_add] at hδ
  have hcomm : Y.map (relativeCommutator δ) = (Y.map δ).map D₀ - A₀ * Y.map δ := by
    rw [← hδ]
    rfl
  rw [eval_form, eval_form]
  change ((Y⁻¹ * Y.map δ).map D₀) i j =
    (Y⁻¹ * Y.map ((relativeCommutator δ).liftKaehlerDifferential.compDer (D k K))) i j
  have hc : (relativeCommutator δ).liftKaehlerDifferential.compDer (D k K) =
      relativeCommutator δ := by ext x; exact Derivation.liftKaehlerDifferential_comp_D _ x
  rw [hc,hcomm,leibniz_matrix,hi,neg_mul,Matrix.mul_assoc,mul_sub]
  rw [sub_eq_add_neg, add_comm]

omit [Differential k] [Differential K] [DifferentialAlgebra k K] in
/-- Over a field generated algebraically by the entries of the fundamental
matrix, its Maurer–Cartan entries span the entire cotangent space. -/
theorem span_forms [CharZero k] (Y : Matrix n n K) (hY : IsUnit Y.det)
    (generated : ∀ x : K, IsAlgebraic (adjoin k (Set.range (fun ij : n × n => Y ij.1 ij.2))) x) :
    Submodule.span K (Set.range (fun ij : n × n => (form Y ij.1 ij.2 : Ω[K⁄k]))) = ⊤ := by
  let V := Submodule.span K (Set.range (fun ij : n × n => (form Y ij.1 ij.2 : Ω[K⁄k])))
  have entry (i j : n) : D k K (Y i j) ∈ V := by
    have row : ∑ l, Y i l • form Y l j = D k K (Y i j) := by
      simp only [form, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hY]
      simp [Matrix.one_apply, ite_smul]
    rw [← row]
    exact V.sum_mem (fun l _ => V.smul_mem _ (Submodule.subset_span ⟨(l,j),rfl⟩))
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  apply (Submodule.span_le.mpr ?_) (InvariantForms.differential_mem_span _ _ (generated x))
  rintro _ ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
  exact entry i j

theorem exists_horizontal_basis [CharZero k] (A : Matrix n n k) (Y : Matrix n n K)
    (hY : IsUnit Y.det) (eqn : Y.map (fun z => z′) = A.map (algebraMap k K) * Y)
    (gen : ∀ x : K, IsAlgebraic (adjoin k (Set.range (fun ij : n × n => Y ij.1 ij.2))) x) :
    ∃ S : Set Ω[K⁄k], ∃ b : Module.Basis S K Ω[K⁄k],
      (∀ i, ∃ l j, b i = form Y l j) ∧ ∀ i, IsHorizontal (b i) := by
  obtain ⟨S,sub,sp,ind⟩ := exists_linearIndependent K
    (Set.range (fun ij : n × n => (form Y ij.1 ij.2 : Ω[K⁄k])))
  rw [span_forms Y hY gen] at sp
  let b := Module.Basis.mk ind (by simpa using sp.ge)
  have each (i : S) : ∃ l j, b i = form Y l j := by
    obtain ⟨⟨l,j⟩,h⟩ := sub i.property
    exact ⟨l,j,(Module.Basis.mk_apply ..).trans h.symm⟩
  refine ⟨S,b,each,?_⟩
  intro i
  obtain ⟨l,j,h⟩ := each i
  exact h ▸ horizontal A Y hY eqn l j

omit [Differential k] [Differential K] [DifferentialAlgebra k K] in
private theorem translate_eval (Y : Matrix n n K) (hY : IsUnit Y.det)
    (σ : K ≃ₐ[k] K) (C : Matrix n n k) (hσ : Y.map σ = C.map (algebraMap k K) * Y)
    (δ : Derivation k K K) (i j : n) :
    σ ((InvariantForms.conjugateDeriv σ δ).liftKaehlerDifferential (form Y i j)) =
      δ.liftKaehlerDifferential (form Y i j) := by
  let C₀ := C.map (algebraMap k K)
  have hprod := congrArg (fun Z : Matrix n n K => Z.map σ) (Matrix.nonsing_inv_mul Y hY)
  rw [Matrix.map_mul,hσ,Matrix.map_one _ (map_zero σ) (map_one σ)] at hprod
  have hleft := congrArg (fun Z : Matrix n n K => Z * Y⁻¹) hprod
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hY,mul_one,one_mul] at hleft
  have hc : C₀.map δ = 0 := by ext l m; exact δ.map_algebraMap _
  have hδ : (Y.map (InvariantForms.conjugateDeriv σ δ)).map σ = C₀ * Y.map δ := by
    trans (Y.map σ).map δ
    · ext l m; exact σ.apply_symm_apply _
    · rw [hσ,leibniz_matrix,hc,zero_mul,zero_add]
  have he : (Y⁻¹ * Y.map (InvariantForms.conjugateDeriv σ δ)).map σ = Y⁻¹ * Y.map δ := by
    rw [Matrix.map_mul,hδ,← Matrix.mul_assoc,hleft]
  simpa only [form, map_sum, map_smul, smul_eq_mul, Derivation.liftKaehlerDifferential_comp_D,
    Matrix.map_apply, Matrix.mul_apply] using congrFun (congrFun he i) j

omit [Differential k] [Differential K] [DifferentialAlgebra k K] in
/-- Left matrix translations preserve the coordinates of a coframe chosen
from the entries of Y⁻¹ dY. These are field automorphisms over k. -/
theorem coordinate_equivariance {S : Type*} (b : Module.Basis S K Ω[K⁄k])
    (Y : Matrix n n K) (hY : IsUnit Y.det) (chosen : ∀ i, ∃ l j, b i = form Y l j)
    (σ : K ≃ₐ[k] K) (C : Matrix n n k) (hσ : Y.map σ = C.map (algebraMap k K) * Y)
    (i : S) (x : K) : b.coord i (D k K (σ x)) = σ (b.coord i (D k K x)) := by
  classical
  let δ := (b.coord i).compDer (D k K)
  have eq : (InvariantForms.conjugateDeriv σ δ).liftKaehlerDifferential = b.coord i := by
    apply b.ext
    intro l
    obtain ⟨u,v,hl⟩ := chosen l
    have he := translate_eval Y hY σ C hσ δ u v
    rw [← hl] at he
    have lift : δ.liftKaehlerDifferential = b.coord i := by
      exact Derivation.liftKaehlerDifferential_unique _ _ δ.liftKaehlerDifferential_comp
    rw [lift] at he
    apply σ.injective
    rw [he]
    by_cases h : l = i <;> simp [Module.Basis.coord_apply,h]
  have hx := congrArg (fun f : Ω[K⁄k] →ₗ[K] K => f (D k K x)) eq
  change (InvariantForms.conjugateDeriv σ δ).liftKaehlerDifferential (D k K x) = _ at hx
  rw [Derivation.liftKaehlerDifferential_comp_D] at hx
  exact (σ.symm_apply_eq.mp hx)

/-- The matrix version of the invariant-form argument on a finite cover.
Once left translations over the algebraically closed base have fixed field k,
the differential system constructs the rest of the required coframe data. -/
theorem no_gauge_on_linear_system_cover [CharZero k] [IsAlgClosed k]
    [Differential.ContainConstants k K] {E : Type*} [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] [FiniteDimensional K E] [Differential E] [DifferentialAlgebra K E]
    [DifferentialAlgebra k E] (A : Matrix n n k) (Y : Matrix n n K) (hY : IsUnit Y.det)
    (eqn : Y.map (fun z => z′) = A.map (algebraMap k K) * Y)
    (gen : ∀ x : K, IsAlgebraic (adjoin k (Set.range (fun ij : n × n => Y ij.1 ij.2))) x)
    (fixed : ∀ x : K,
      (∀ (σ : K ≃ₐ[k] K) (C : Matrix n n k), Y.map σ = C.map (algebraMap k K) * Y → σ x = x) →
      ∃ a : k, algebraMap k K a = x)
    (w L M U V : E) (hw : Transcendental k w) (hU : U ≠ 0) (hV : V ≠ 0)
    (hL : L′ = U′/U) (hM : M′ = V′/V)
    (h₁ : IsAlgebraic (adjoin k {L,M}) w) (h₂ : IsAlgebraic (adjoin k {U,V}) w) : False := by
  obtain ⟨S,b,chosen,horizontal⟩ := exists_horizontal_basis A Y hY eqn gen
  let G : Set (K ≃ₐ[k] K) := {σ | ∃ C : Matrix n n k, Y.map σ = C.map (algebraMap k K) * Y}
  apply InvariantForms.no_gauge_on_invariant_cover b horizontal G _ _ w L M U V hw hU hV hL hM h₁ h₂
  · exact fun x hx => fixed x (fun σ C hC => hx σ ⟨C,hC⟩)
  · intro σ hσ
    obtain ⟨C,hC⟩ := hσ
    exact coordinate_equivariance b Y hY chosen σ C hC

end
end GaussianEndpoint.LinearSystemForms
