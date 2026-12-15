import GaussianEndpoint.NormalizedEndpoint
import GaussianEndpoint.NormalizedOutputTransfer
import GaussianEndpoint.IndependentSamples

/-! Finite independent scalar menus cannot choose the coordinates of a Fisher
midpoint or two path samples on an open four-dimensional endpoint chart. -/
namespace GaussianEndpoint.NormalizedWitness
open Filter MeromorphicGerm HorizontalMetric OutputGermField
open scoped Topology
noncomputable section

/-- A midpoint cannot be selected even if each individual covariance or mean
coordinate has its own finite menu and its own tower. -/
theorem no_independent_midpoint_selection :
    ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∀ (ι : Fin 5 → Type*) [∀ k, Finite (ι k)]
        (M : (k : Fin 5) → ι k → ScalarMenuEntry p.1) (C : ℝ → GaussianCurve),
      (∀ᶠ t in 𝓝 p.1, IsPathMinimizer (t,p.2) (C t)) →
      ¬ (∀ᶠ t in 𝓝[≠] p.1, scalarMenuAgrees M (C t) (1/2) t) := by
  have obs := midpoint_lifts_of (fun _ F => RankOneInverseTower F) mixed_endpoint_obstruction
  filter_upwards [obs] with p hp he ι hι M C hC hs
  obtain ⟨F, hF, hl⟩ := scalar_menu_lift hs
  exact hp he F hF C hC hl

/-- Two independent evaluations at s and 2s each allow a separate finite
menu of towers and pointwise choices for every scalar coordinate. -/
theorem no_independent_two_sample_selection :
    ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∀ (ι κ : Fin 5 → Type*) [∀ k, Finite (ι k)] [∀ k, Finite (κ k)]
        (M : (k : Fin 5) → ι k → ScalarMenuEntry p.1)
        (N : (k : Fin 5) → κ k → ScalarMenuEntry p.1)
        (C : ℝ → GaussianCurve) (s : ℝ → ℝ),
      (∀ᶠ t in 𝓝 p.1, IsPathMinimizer (t,p.2) (C t)) →
      (∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) →
      ¬ (∀ᶠ t in 𝓝[≠] p.1, scalarMenuAgrees M (C t) (s t) t ∧
          scalarMenuAgrees N (C t) (2*s t) t) := by
  have obs := two_lifts_of (fun _ F => RankOneInverseTower F) mixed_endpoint_obstruction
  filter_upwards [obs] with p hp he ι κ hι hκ M N C s hC hr hs
  obtain ⟨F, tower, hl⟩ := scalar_pair_lifts hs
  exact hp he F tower C s hC hr hl

/-- The absolute arc-length obstruction permits ten independent scalar
menus, with arbitrary switches between branches near the endpoint. -/
theorem no_independent_absolute_sample_selection :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
      ∀ (ι κ : Fin 5 → Type*) [∀ k, Finite (ι k)] [∀ k, Finite (κ k)]
        (M : (k : Fin 5) → ι k → ScalarMenuEntry p.1)
        (N : (k : Fin 5) → κ k → ScalarMenuEntry p.1) (C : ℝ → GaussianCurve),
      (∀ᶠ t in 𝓝 p.1, IsPathMinimizer (t,p.2) (C t)) →
      ¬ (∀ᶠ t in 𝓝[≠] p.1, scalarMenuAgrees M (C t) (d/(C t).fisherLength) t ∧
          scalarMenuAgrees N (C t) (2*d/(C t).fisherLength) t) := by
  obtain ⟨d, hd, obs⟩ := absolute_lifts_of (fun _ F => RankOneInverseTower F) mixed_endpoint_obstruction
  refine ⟨d, hd, ?_⟩
  filter_upwards [obs] with p hp he ι κ hι hκ M N C hC hs
  obtain ⟨F, tower, hl⟩ := scalar_pair_lifts hs
  exact (hp he C hC).2 F tower hl

/-- Every coordinate has a finite scalar menu, and every menu candidate
carries its own mixed tower. Branch choices may depend arbitrarily on the point. -/
def HasFinitePathOutput {a : ℝ} (C : ℝ → GaussianCurve) (s : ℝ → ℝ) : Prop :=
  ∃ (n : Fin 5 → ℕ) (M : (k : Fin 5) → Fin (n k) → ScalarMenuEntry a),
    ∀ᶠ t in 𝓝[≠] a, scalarMenuAgrees M (C t) (s t) t

/-- One open chart and one positive absolute distance work for every finite
menu, every constant-speed minimizing path, and all admissible sample fractions. -/
theorem open_path_obstructions :
    ∃ (U : Set Params) (d : ℝ), IsOpen U ∧ U.Nonempty ∧ 0 < d ∧
      ∀ p ∈ U, positiveMeans p ∧
        (∃ C : GaussianCurve, IsPathMinimizer p C ∧ ∀ P : GaussianCurve, IsPathMinimizer p P →
          ∀ s ∈ Set.Icc 0 1, P.coordinates s = C.coordinates s) ∧
        ∀ C : ℝ → GaussianCurve, (∀ᶠ t in 𝓝 p.1, IsPathMinimizer (t,p.2) (C t)) →
          (∀ᶠ t in 𝓝 p.1, 2*d < (C t).fisherLength) ∧
          ¬ HasFinitePathOutput (a := p.1) C (fun _ => 1/2) ∧
          (∀ s : ℝ → ℝ, (∀ᶠ t in 𝓝 p.1, 0 < s t ∧ 2*s t ≤ 1) →
            ¬ (HasFinitePathOutput (a := p.1) C s ∧ HasFinitePathOutput (a := p.1) C (fun t => 2*s t))) ∧
          ¬ (HasFinitePathOutput (a := p.1) C (fun t => d/(C t).fisherLength) ∧
             HasFinitePathOutput (a := p.1) C (fun t => 2*d/(C t).fisherLength)) := by
  obtain ⟨d,hd,ha⟩ := absolute_lifts_of (fun _ F => RankOneInverseTower F) mixed_endpoint_obstruction
  have h := unique_minimizing_path.and (no_independent_midpoint_selection.{0}.and
    (no_independent_two_sample_selection.{0}.and ha))
  obtain ⟨V,sub,vo,vb⟩ := mem_nhds_iff.mp h
  refine ⟨V ∩ {p | positiveMeans p},d,vo.inter (isOpen_lt continuous_const
    (show Continuous (fun p : Params => p.2.2.1*p.2.2.2) by fun_prop)),?_,hd,?_⟩
  · have ct : ContinuousAt (fun t : ℝ => ((8,2,t,t) : Params)) 0 := by fun_prop
    have near := ct.tendsto.eventually (vo.mem_nhds vb)
    have pos := (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0)
    obtain ⟨t,v,gt⟩ := ((near.filter_mono nhdsWithin_le_nhds).and pos).exists
    exact ⟨(8,2,t,t),v,mul_pos gt gt⟩
  · intro p hp
    obtain ⟨hu,hm,hs,hl⟩ := sub hp.1
    refine ⟨hp.2,hu hp.2,?_⟩
    intro C hC
    obtain ⟨length,noAbs⟩ := hl hp.2 C hC
    refine ⟨length,?_,?_,?_⟩
    · rintro ⟨n,M,hM⟩
      exact hm hp.2 _ M C hC hM
    · rintro s h ⟨⟨n,M,hM⟩,⟨m,N,hN⟩⟩
      exact hs hp.2 _ _ M N C s hC h (hM.and hN)
    · rintro ⟨⟨n,M,hM⟩,⟨m,N,hN⟩⟩
      obtain ⟨F,hF,lifts⟩ := scalar_pair_lifts (hM.and hN)
      exact noAbs F hF lifts

end
end GaussianEndpoint.NormalizedWitness
