import GaussianEndpoint.InverseTower
import GaussianEndpoint.TowerCompositum

/-! A finite compositum of towers permits independent inverse-primitive
adjunctions from its original factors. -/

namespace GaussianEndpoint
open IntermediateField Polynomial
open scoped Differential IntermediateField

noncomputable section

variable {B K : Type*} [Field B] [Field K] [Algebra B K] [Differential K]
  [Differential B] [DifferentialAlgebra B K]

omit [Differential B] [DifferentialAlgebra B K] in
/-- An inverse-integral equation persists when its coefficients are
viewed in a larger differential field inside the same ambient field. -/
theorem inverse_equations_over {F G : IntermediateField B K}
    (inc : F ≤ G) (hF : DifferentiallyClosed F) (hG : DifferentiallyClosed G)
    (t u : K) (p : F[X]) (b : F) (degree : 2 ≤ p.natDegree)
    (constant : letI := restrictedDifferential F hF; Differential.mapCoeffs p = 0)
    (hb : b ≠ 0) (dt : t′ = algebraMap F K b*u)
    (du : u′ = algebraMap F K b*u^2*aeval t p.derivative) :
    ∃ (q : G[X]) (c : G), 2 ≤ q.natDegree ∧
      (letI := restrictedDifferential G hG; Differential.mapCoeffs q = 0) ∧ c ≠ 0 ∧
      t′ = algebraMap G K c*u ∧ u′ = algebraMap G K c*u^2*aeval t q.derivative := by
  let := restrictedDifferential F hF
  let := restrictedDifferential G hG
  let emb : F →+* G := (inclusion inc).toRingHom
  let := emb.toAlgebra
  let : IsScalarTower F G K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let q := p.map emb
  have qc : Differential.mapCoeffs q = 0 := by
    apply AddMonoidAlgebra.ext
    ext n : 1
    rw [Differential.coeff_mapCoeffs, Polynomial.coeff_zero,
      show q.coeff n = emb (p.coeff n) from coeff_map ..]
    apply Subtype.ext
    have hc := congrArg (fun r : F[X] ↦ r.coeff n) constant
    rw [Differential.coeff_mapCoeffs, Polynomial.coeff_zero] at hc
    exact congrArg (fun x : F ↦ (x:K)) hc
  have qd : aeval t q.derivative = aeval t p.derivative := by
    rw [show q.derivative = p.derivative.map emb from derivative_map ..]
    exact aeval_map_algebraMap G t _
  exact ⟨q,emb b,by simpa [q] using degree,qc,(_root_.map_ne_zero emb).mpr hb,dt,qd ▸ du⟩

private theorem inverse_step_over_sup {P F : IntermediateField B K}
    (prev : RankOneInverseTower (P ⊔ F))
    (hF : DifferentiallyClosed F) (t u : K) (p : F[X]) (b : F)
    (degree : 2 ≤ p.natDegree)
    (constant : letI := restrictedDifferential F hF; Differential.mapCoeffs p = 0)
    (hu : u ≠ 0) (hb : b ≠ 0)
    (dt : t′ = algebraMap F K b*u) (du : u′ = algebraMap F K b*u^2*aeval t p.derivative) :
    RankOneInverseTower (P ⊔ F⟮t,u⟯.restrictScalars B) := by
  let G := P ⊔ F
  have hG : DifferentiallyClosed G := prev.closed
  obtain ⟨q,c,d,hq,hc,ht,hu'⟩ :=
    inverse_equations_over le_sup_right hF hG t u p b degree constant hb dt du
  have nextTower := RankOneInverseTower.inverse prev hG t u q c d hq hu hc ht hu'
  simpa only [G, restrictScalars_adjoin_eq_sup, sup_assoc] using nextTower

/-- The compositum of two mixed towers is again a mixed tower. The inverse
stage uses the same two field elements after extension of its coefficients. -/
theorem RankOneInverseTower.sup [CharZero B] {P F : IntermediateField B K}
    (hP : RankOneInverseTower P) (hF : RankOneInverseTower F) : RankOneInverseTower (P ⊔ F) := by
  induction hF with
  | base => simpa using hP
  | rankOne _ inc closed degree ih =>
    exact .rankOne ih (sup_le_sup_left inc P) (differentiallyClosed_sup hP.closed closed)
      (rankOneStep_sup P inc degree)
  | inverse _ closed t u p b hd hc hu hb dt du ih =>
    exact inverse_step_over_sup ih closed t u p b hd hc hu hb dt du

/-- A single mixed tower contains the fields of any finite collection of
separately evaluated outputs. -/
theorem RankOneInverseTower.finset_sup [CharZero B] {ι : Type*} (s : Finset ι)
    (fields : ι → IntermediateField B K) (h : ∀ i ∈ s, RankOneInverseTower (fields i)) :
    RankOneInverseTower (s.sup fields) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .base
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    exact (h i (Finset.mem_insert_self _ _)).sup (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

end
end GaussianEndpoint
