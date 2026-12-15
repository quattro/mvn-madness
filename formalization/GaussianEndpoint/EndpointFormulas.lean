import GaussianEndpoint.AffineFisher
import GaussianEndpoint.IndependentSamples
import GaussianEndpoint.ElementaryGerms

/-! Scalar and Gaussian-coordinate formulas on a regular endpoint slice.
Each branch of each coordinate may have its own differential field. -/
namespace GaussianEndpoint
open Filter MeromorphicGerm HorizontalMetric AffineFisher
open scoped Topology
noncomputable section

/-- The germ is represented by finitely many meromorphic output branches. -/
def HasScalarFormula (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ M : Fin n → ScalarMenuEntry a, ∀ᶠ t in 𝓝[≠] a, ∃ i, (M i).value t = f t

namespace HasScalarFormula
variable {a : ℝ} {f g : ℝ → ℝ}

theorem const (c : ℝ) : HasScalarFormula a (fun _ => c) := by
  let F : IntermediateField (RationalParameter a) (At a) := ⊥
  refine ⟨1,fun _ => ⟨F,.base,fun _ => c,RepresentsIn.const _ c⟩,?_⟩
  exact Eventually.of_forall fun _ => ⟨0,rfl⟩

theorem congr (h : HasScalarFormula a f) (e : f =ᶠ[𝓝[≠] a] g) : HasScalarFormula a g := by
  obtain ⟨n,M,h⟩ := h
  exact ⟨n,M,(h.and e).mono fun _ z => z.2 ▸ z.1⟩

private theorem combine (op : ℝ → ℝ → ℝ)
    (closed : ∀ (F : IntermediateField ℂ (At a)) (f g : ℝ → ℝ), RepresentsIn F f →
      RepresentsIn F g → RepresentsIn F (fun t => op (f t) (g t)))
    (hf : HasScalarFormula a f) (hg : HasScalarFormula a g) :
    HasScalarFormula a (fun t => op (f t) (g t)) := by
  classical
  letI : CharZero (RationalParameter a) := charZero_of_injective_algebraMap (algebraMap ℂ (RationalParameter a)).injective
  obtain ⟨m,M,hM⟩ := hf
  obtain ⟨n,N,hN⟩ := hg
  let entry : Fin m × Fin n → ScalarMenuEntry a := fun ij =>
    let x := M ij.1
    let y := N ij.2
    ⟨x.field ⊔ y.field,x.tower.sup y.tower,fun t => op (x.value t) (y.value t),
      closed _ _ _ (x.represents.mono (show x.field ≤ x.field ⊔ y.field from le_sup_left))
        (y.represents.mono (show y.field ≤ x.field ⊔ y.field from le_sup_right))⟩
  let e := Fintype.equivFin (Fin m × Fin n)
  refine ⟨_,fun i => entry (e.symm i),?_⟩
  filter_upwards [hM,hN] with t x y
  obtain ⟨i,hi⟩ := x
  obtain ⟨j,hj⟩ := y
  exact ⟨e (i,j),by simp only [Equiv.symm_apply_apply]; exact congrArg₂ op hi hj⟩

theorem add (hf : HasScalarFormula a f) (hg : HasScalarFormula a g) :
    HasScalarFormula a (fun t => f t+g t) := combine (·+·) (fun _ _ _ => RepresentsIn.add) hf hg

theorem mul (hf : HasScalarFormula a f) (hg : HasScalarFormula a g) :
    HasScalarFormula a (fun t => f t*g t) := combine (·*·) (fun _ _ _ => RepresentsIn.mul) hf hg

end HasScalarFormula

def HasGaussianFormula (a : ℝ) (C : ℝ → GaussianCurve) (s : ℝ → ℝ) : Prop :=
  ∀ k, HasScalarFormula a (fun t => gaussianCoordinate (C t) (s t) k)

theorem HasGaussianFormula.menu {a : ℝ} {C : ℝ → GaussianCurve} {s : ℝ → ℝ}
    (h : HasGaussianFormula a C s) :
    ∃ (n : Fin 5 → ℕ) (M : (k : Fin 5) → Fin (n k) → ScalarMenuEntry a),
      ∀ᶠ t in 𝓝[≠] a, scalarMenuAgrees M (C t) (s t) t := by
  choose n M hM using h
  exact ⟨n,M,eventually_all.mpr hM⟩

/-- Every coordinate of a fixed affine change is polynomial in the old mean
and covariance entries. This also transports independently selected branches. -/
theorem HasGaussianFormula.push {a : ℝ} {C : ℝ → GaussianCurve} {s : ℝ → ℝ}
    (h : HasGaussianFormula a C s) (A : AffineFisher.Mˣ) (z : AffineFisher.V) :
    HasGaussianFormula a (fun t => push A z (C t)) s := by
  let c := HasScalarFormula.const (a := a)
  have hu : HasScalarFormula a (fun t => (C t).u (s t)) := h 0
  have hv : HasScalarFormula a (fun t => (C t).v (s t)) := h 1
  have hx : HasScalarFormula a (fun t => (C t).a (s t)) := h 2
  have hy : HasScalarFormula a (fun t => (C t).b (s t)) := h 3
  have hz : HasScalarFormula a (fun t => (C t).c (s t)) := h 4
  have μ (i : Fin 2) := (c (z i)).add (((c ((A:M) i 0)).mul hu).add ((c ((A:M) i 1)).mul hv))
  have cv (i j : Fin 2) :=
    ((((c ((A:M) i 0)).mul hx).add ((c ((A:M) i 1)).mul hy)).mul (c ((A:M) j 0))).add
      ((((c ((A:M) i 0)).mul hy).add ((c ((A:M) i 1)).mul hz)).mul (c ((A:M) j 1)))
  intro k
  fin_cases k <;> simp [gaussianCoordinate,AffineFisher.push,AffineFisher.congruence,Matrix.mulVec,
    dotProduct,Matrix.mul_apply,Fin.sum_univ_two,HorizontalMetric.sym2]
  exacts [μ 0,μ 1,cv 0 0,cv 0 1,cv 1 1]

end
end GaussianEndpoint
