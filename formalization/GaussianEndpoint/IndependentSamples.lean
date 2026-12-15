import GaussianEndpoint.AdmissibleEndpoint
import GaussianEndpoint.FiniteMenu
import GaussianEndpoint.FisherArcOutput
import GaussianEndpoint.InverseEndpoint
import GaussianEndpoint.MixedCompositum

/-! Independent choices of towers and branches for the five scalar coordinates
of each returned Gaussian and for successive evaluations of a path. -/

namespace GaussianEndpoint
open Filter MeromorphicGerm HorizontalMetric OutputGermField
open scoped Topology

noncomputable section

variable {a : ℝ}

local instance (a : ℝ) : Differential (RationalParameter a) :=
  restrictedDifferential _ (rationalParameter_closed a)
local instance (a : ℝ) : DifferentialAlgebra (RationalParameter a) (At a) :=
  restrictedDifferential_algebra _ (rationalParameter_closed a)
local instance (a : ℝ) : CharZero (RationalParameter a) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (RationalParameter a)).injective

/-- View all entries of a Gaussian candidate in a larger field. -/
def GaussianMenuEntry.mono {F G : IntermediateField (RationalParameter a) (At a)}
    (m : GaussianMenuEntry a F) (h : F ≤ G) : GaussianMenuEntry a G :=
  ⟨m.meanU, m.meanV, m.covA, m.covB, m.covC, m.u_mem.mono h, m.v_mem.mono h,
    m.a_mem.mono h, m.b_mem.mono h, m.c_mem.mono h⟩

/-- A candidate scalar output carries its own mixed tower. -/
structure ScalarMenuEntry (a : ℝ) where
  field : IntermediateField (RationalParameter a) (At a)
  tower : FieldCopies.Admissible field
  value : ℝ → ℝ
  represents : RepresentsIn (field.restrictScalars ℂ) value

/-- Coordinate order for independent scalar menus: the means, followed by
the upper triangular covariance entries. -/
def gaussianCoordinate (C : GaussianCurve) (s : ℝ) : Fin 5 → ℝ :=
  ![C.u s, C.v s, C.a s, C.b s, C.c s]

/-- Agreement allows a separate, pointwise choice for each scalar output. -/
def scalarMenuAgrees {ι : Fin 5 → Type*} (M : (k : Fin 5) → ι k → ScalarMenuEntry a)
    (C : GaussianCurve) (s t : ℝ) : Prop :=
  ∀ k, ∃ i, (M k i).value t = gaussianCoordinate C s k

private def jointField (M : Fin 5 → ScalarMenuEntry a) : IntermediateField (RationalParameter a) (At a) :=
  Finset.univ.sup (fun k => (M k).field)

private theorem jointTower (M : Fin 5 → ScalarMenuEntry a) : FieldCopies.Admissible (jointField M) :=
  FieldCopies.Admissible.finset_sup _ _ (fun k _ => (M k).tower)

private def jointCandidate (M : Fin 5 → ScalarMenuEntry a) : GaussianMenuEntry a (jointField M) := by
  have h (k : Fin 5) : RepresentsIn ((jointField M).restrictScalars ℂ) (M k).value :=
    (M k).represents.mono (show (M k).field ≤ jointField M from Finset.le_sup (f := fun k => (M k).field) (Finset.mem_univ k))
  exact ⟨(M 0).value, (M 1).value, (M 2).value, (M 3).value, (M 4).value, h 0, h 1, h 2, h 3, h 4⟩

private theorem chooseCandidate {ι : Fin 5 → Type*}
    {M : (k : Fin 5) → ι k → ScalarMenuEntry a} {C : GaussianCurve} {s t : ℝ}
    (h : scalarMenuAgrees M C s t) :
    ∃ i : (k : Fin 5) → ι k, (jointCandidate (fun k => M k (i k))).agrees C s t := by
  choose i hi using h
  exact ⟨i, hi 0, hi 1, hi 2, hi 3, hi 4⟩

theorem scalar_menu_lift {ι : Fin 5 → Type*} [∀ k, Finite (ι k)]
    {M : (k : Fin 5) → ι k → ScalarMenuEntry a} {C : ℝ → GaussianCurve} {s : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝[≠] a, scalarMenuAgrees M (C t) (s t) t) :
    ∃ F : IntermediateField (RationalParameter a) (At a), FieldCopies.Admissible F ∧ GaussianLiftValue F C s := by
  obtain ⟨i,hi⟩ := finite_gaussian_menu_lift
    (fun (i : (k : Fin 5) → ι k) => jointField (fun k => M k (i k)))
    (fun i => jointCandidate (fun k => M k (i k))) C s (h.mono fun _ => chooseCandidate)
  exact ⟨_, jointTower (fun k => M k (i k)), hi⟩

/-- A midpoint cannot be selected even if each individual covariance or mean
coordinate has its own finite menu and its own tower. -/
theorem no_independent_midpoint_selection :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ (ι : Fin 5 → Type*) [∀ k, Finite (ι k)]
        (M : (k : Fin 5) → ι k → ScalarMenuEntry p.1) (C : ℝ → GaussianCurve),
      (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      ¬ (∀ᶠ t in 𝓝[≠] p.1, scalarMenuAgrees M (C t) (1/2) t) := by
  have obs := fisher_midpoint_lift_of FieldCopies.formulas FieldCopies.all_witness
  filter_upwards [obs] with p hp he ι hι M C hC hs
  obtain ⟨F, hF, hl⟩ := scalar_menu_lift hs
  exact hp he F hF C hC hl

private theorem choose_on_filter {ι : Fin 5 → Type*} [∀ k, Finite (ι k)]
    {M : (k : Fin 5) → ι k → ScalarMenuEntry a} {C : ℝ → GaussianCurve} {s : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝[≠] a, scalarMenuAgrees M (C t) (s t) t) :
    ∃ i : (k : Fin 5) → ι k, ∀ᶠ t in (pointFilter a : Filter ℝ),
      (jointCandidate (fun k => M k (i k))).agrees (C t) (s t) t :=
  (Ultrafilter.eventually_exists_iff (f := pointFilter a)).mp
    ((h.mono fun _ => chooseCandidate).filter_mono (Ultrafilter.of_le _))

private theorem lift_over_larger_field {P G : IntermediateField (RationalParameter a) (At a)}
    (m : GaussianMenuEntry a P) (inc : P ≤ G) (C : ℝ → GaussianCurve) (s : ℝ → ℝ)
    (hm : ∀ᶠ t in (pointFilter a : Filter ℝ), m.agrees (C t) (s t) t) : GaussianLiftValue G C s :=
  (m.mono inc).liftValue_of_agrees C s hm

theorem scalar_pair_lifts {ι κ : Fin 5 → Type*} [∀ k, Finite (ι k)] [∀ k, Finite (κ k)]
    {M : (k : Fin 5) → ι k → ScalarMenuEntry a} {N : (k : Fin 5) → κ k → ScalarMenuEntry a}
    {C : ℝ → GaussianCurve} {s r : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝[≠] a, scalarMenuAgrees M (C t) (s t) t ∧ scalarMenuAgrees N (C t) (r t) t) :
    ∃ F : IntermediateField (RationalParameter a) (At a),
      FieldCopies.Admissible F ∧ GaussianLiftValue F C s ∧ GaussianLiftValue F C r := by
  obtain ⟨i, hi⟩ := choose_on_filter (h.mono fun _ hx => hx.1)
  obtain ⟨j, hj⟩ := choose_on_filter (h.mono fun _ hx => hx.2)
  let P := jointField (fun k => M k (i k))
  let Q := jointField (fun k => N k (j k))
  refine ⟨P ⊔ Q, (jointTower (fun k => M k (i k))).sup (jointTower (fun k => N k (j k))), ?_, ?_⟩
  · exact lift_over_larger_field _ (le_sup_left : P ≤ P ⊔ Q) C s hi
  · exact lift_over_larger_field _ (le_sup_right : Q ≤ P ⊔ Q) C r hj

/-- Two independent evaluations at s and 2s each allow a separate finite
menu of towers and pointwise choices for every scalar coordinate. -/
theorem no_independent_two_sample_selection :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ (ι κ : Fin 5 → Type*) [∀ k, Finite (ι k)] [∀ k, Finite (κ k)]
        (M : (k : Fin 5) → ι k → ScalarMenuEntry p.1)
        (N : (k : Fin 5) → κ k → ScalarMenuEntry p.1)
        (C : ℝ → GaussianCurve) (s : ℝ → ℝ),
      (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      (∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) →
      ¬ (∀ᶠ t in 𝓝[≠] p.1, scalarMenuAgrees M (C t) (s t) t ∧
          scalarMenuAgrees N (C t) (2*s t) t) := by
  have obs := two_fisher_lifts_of FieldCopies.formulas FieldCopies.all_witness
  filter_upwards [obs] with p hp he ι κ hι hκ M N C s hC hr hs
  obtain ⟨F, tower, hl⟩ := scalar_pair_lifts hs
  exact hp he F tower C s hC hr hl

/-- The absolute arc-length obstruction permits ten independent scalar
menus, with arbitrary switches between branches near the endpoint. -/
theorem no_independent_absolute_sample_selection :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      ∀ (ι κ : Fin 5 → Type*) [∀ k, Finite (ι k)] [∀ k, Finite (κ k)]
        (M : (k : Fin 5) → ι k → ScalarMenuEntry p.1)
        (N : (k : Fin 5) → κ k → ScalarMenuEntry p.1) (C : ℝ → GaussianCurve),
      (∀ᶠ t in 𝓝 p.1, WitnessMinimizer t p.2 (C t)) →
      ¬ (∀ᶠ t in 𝓝[≠] p.1, scalarMenuAgrees M (C t) (d/(C t).fisherLength) t ∧
          scalarMenuAgrees N (C t) (2*d/(C t).fisherLength) t) := by
  obtain ⟨d, hd, obs⟩ := absolute_fisher_lifts_of FieldCopies.formulas FieldCopies.all_witness
  refine ⟨d, hd, ?_⟩
  filter_upwards [obs] with p hp he ι κ hι hκ M N C hC hs
  obtain ⟨F, tower, hl⟩ := scalar_pair_lifts hs
  exact (hp he F tower C hC).2 hl

end
end GaussianEndpoint
