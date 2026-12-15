import GaussianEndpoint.AdmissibleTower
import GaussianEndpoint.LinearSystemForms

/-! If F is generated over k by a fundamental solution, the ratio of
two images of that solution has constant entries. -/
namespace GaussianEndpoint.FieldCopies
open IntermediateField
open scoped Differential
noncomputable section
universe u
variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Differential F]
  {n : Type*} [Fintype n] [DecidableEq n]

theorem fundamental_matrix (A : Matrix n n k) (Y : Matrix n n F)
    (unit : IsUnit Y.det) (eqn : Y.map (fun z ↦ z′) = A.map (algebraMap k F) * Y)
    (gen : adjoin k (Set.range (fun p : n × n ↦ Y p.1 p.2)) = ⊤) :
    ConstantCompositum k F := by
  classical
  intro U _ _ _ _ σ j dσ dj
  let D := (Differential.deriv : Derivation ℤ U U)
  let H := A.map (algebraMap k U)
  have image (f : F →ₐ[k] U) (df : ∀ a, (f a)′ = f a′) :
      (Y.map f).map D = H * Y.map f := by
    ext i l
    change (f (Y i l))′ = _
    rw [df]
    have r := congrArg f (congrFun (congrFun eqn i) l)
    simpa [Matrix.mul_apply, H, map_sum] using r
  let X := Y.map σ
  let Z := X⁻¹ * Y.map j
  have hX : IsUnit X.det := by
    have h : IsUnit (σ Y.det) := unit.map σ.toRingHom
    rw [AlgHom.map_det] at h
    exact h
  have hZ : X * Z = Y.map j := by
    unfold Z
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX, one_mul]
  have zero : Z.map D = 0 := by
    have dz := LinearSystemForms.leibniz_matrix D X Z
    rw [hZ,image j dj, show X.map D = H * X from image σ dσ,
      Matrix.mul_assoc, hZ] at dz
    have hz : X * Z.map D = 0 := add_left_cancel (dz.symm.trans (add_zero _).symm)
    calc
      Z.map D = X⁻¹ * (X * Z.map D) := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hX,one_mul]
      _ = 0 := by rw [hz,mul_zero]
  let := σ.toRingHom.toAlgebra
  let B := adjoin F {c : U | c′ = 0}
  have entries (i l : n) : j (Y i l) ∈ B := by
    change (Y.map j) i l ∈ B
    rw [← hZ, Matrix.mul_apply]
    exact B.sum_mem (fun m _ ↦ B.mul_mem (B.algebraMap_mem (Y i m))
      (subset_adjoin _ _ (show (Z m l)′ = 0 from congrFun (congrFun zero m) l)))
  intro x
  have hx : x ∈ adjoin k (Set.range (fun p : n × n ↦ Y p.1 p.2)) := by rw [gen]; exact mem_top
  change j x ∈ B
  induction hx using adjoin_induction with
  | mem _ h => obtain ⟨p,rfl⟩ := h; exact entries _ _
  | algebraMap a => rw [j.commutes, ← σ.commutes]; exact B.algebraMap_mem _
  | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
  | mul _ _ _ _ h g => rw [map_mul]; exact mul_mem h g
  | inv _ _ h => rw [map_inv₀]; exact inv_mem h

/-- A fundamental matrix of any finite size generates an admissible
stage, without first constructing a universal differential field. -/
theorem Reach.linearSystem {A P Q : IntermediateField k F} (prev : Reach A P)
    (inc : P ≤ Q) (closed : DifferentiallyClosed Q)
    (M : Matrix n n P) (Y : Matrix n n Q) (unit : IsUnit Y.det)
    (system : letI := (inclusion inc).toRingHom.toAlgebra
              letI := restrictedDifferential Q closed
              Y.map (fun z ↦ z′) = M.map (algebraMap P Q) * Y ∧
              adjoin P (Set.range (fun p : n × n ↦ Y p.1 p.2)) = ⊤) :
    Reach A Q := by
  let := (inclusion inc).toRingHom.toAlgebra
  let := restrictedDifferential Q closed
  exact .normal prev inc closed (fundamental_matrix M Y unit system.1 system.2)

end
end GaussianEndpoint.FieldCopies
