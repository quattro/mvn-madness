import GaussianEndpoint.SlopeField
import GaussianEndpoint.DifferentialOrder

/-! Differential stability of the sharp second-order field of the endpoint branch. -/
namespace GaussianEndpoint.SlopeField
open IntermediateField
open scoped Differential IntermediateField
noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]
variable [Differential k] [Differential K] [DifferentialAlgebra k K]

theorem one_log_stable (w V M : K) (v : IsAlgebraic k⟮w⟯ V) (hM : M′=V′/V)
    (slope : w′ ∈ (algebraicClosure k⟮w⟯ K)⟮M⟯) :
    DifferentiallyClosed (((algebraicClosure k⟮w⟯ K)⟮M⟯.restrictScalars k⟮w⟯).restrictScalars k) := by
  let A := algebraicClosure k⟮w⟯ K
  let T := (A⟮M⟯.restrictScalars k⟮w⟯).restrictScalars k
  have inc (x : K) (h : x ∈ A) : x ∈ T := A⟮M⟯.algebraMap_mem (⟨x,h⟩ : A)
  have wm := inc w (A.algebraMap_mem (AdjoinSimple.gen k w))
  have incl (x : K) (h : x ∈ A) : x′ ∈ T :=
    InverseStep.deriv_mem_over_parameter w x T wm slope (mem_algebraicClosure_iff.mp h) (inc _ h)
  have dm : M′ ∈ T := by rw [hM]; exact T.div_mem (incl _ (mem_algebraicClosure_iff.mpr v)) (inc _ (mem_algebraicClosure_iff.mpr v))
  intro z hz
  apply adjoin_induction (motive := fun z _ => z′ ∈ T) (s := {M}) (x := z) (h := hz)
  · intro z h
    exact (Set.mem_singleton_iff.mp h) ▸ dm
  · intro z
    exact incl _ z.property
  · intro x y _ _ dx dy
    rw [map_add]
    exact T.add_mem dx dy
  · intro x h dx
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact T.mul_mem (T.neg_mem (pow_mem (T.inv_mem h) (2 : ℕ))) dx
  · intro x y hx hy dx dy
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact T.add_mem (T.mul_mem hx dy) (T.mul_mem hy dx)

omit [Differential k] [DifferentialAlgebra k K] in
/-- Every higher derivative in the one-log field is algebraic over the fiber
coordinate and its first derivative once a first-order equation is excluded. -/
theorem algebraic_over_slope (w M : K) (slope : w′ ∈ (algebraicClosure k⟮w⟯ K)⟮M⟯)
    (hw : Transcendental k⟮w⟯ w′) (z : K) (hz : z ∈ (algebraicClosure k⟮w⟯ K)⟮M⟯) :
    IsAlgebraic (k⟮w⟯)⟮w′⟯ z := by
  let S := k⟮w⟯
  let A := algebraicClosure S K
  let B := (A⟮M⟯).restrictScalars S
  let d : B := ⟨w′,slope⟩
  let v : B := ⟨z,hz⟩
  have td : Transcendental S d := fun h => hw ((isAlgebraic_algHom_iff B.val B.val.injective).mpr h)
  have deg : Algebra.trdeg S B ≤ 1 := by
    have h := trdeg_add_eq S A (A := A⟮M⟯)
    rw [trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic S K), zero_add] at h
    change Algebra.trdeg S A⟮M⟯ ≤ 1
    rw [←h]
    exact trdeg_simple_le_one M
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap k B).injective
  exact (simple_algebraic_iff B d v).mpr ((separable_over_parameter d td deg v).isIntegral.isAlgebraic)

/-- The actual second derivative satisfies an algebraic equation over k(w,w′). -/
theorem second_order (w U V R L M : K) (hs : L=R*M) (hL : L′=U′/U) (hM : M′=V′/V)
    (u : IsAlgebraic k⟮w⟯ U) (v : IsAlgebraic k⟮w⟯ V) (r : IsAlgebraic k⟮w⟯ R)
    (wr : IsAlgebraic k⟮R⟯ w) (vt : Transcendental k V)
    (first : Transcendental k⟮w⟯ w′) : IsAlgebraic (k⟮w⟯)⟮w′⟯ w′′ := by
  have slope := slope_mem w U V R L M hs hL hM u v r wr vt
  exact algebraic_over_slope w M slope first w′′ (one_log_stable w V M v hM slope w′ slope)

end
end GaussianEndpoint.SlopeField
