import GaussianEndpoint.FisherMidpointOutput

/-! Finite menus may switch at arbitrary points. One branch agrees in the
ultrafilter, which permits simultaneous recovery of the Gaussian lift. -/

namespace GaussianEndpoint

open Filter MeromorphicGerm HorizontalMetric OutputGermField
open scoped Topology

noncomputable section

structure GaussianMenuEntry (a : ℝ) (F : IntermediateField (RationalParameter a) (At a)) where
  meanU : ℝ → ℝ
  meanV : ℝ → ℝ
  covA : ℝ → ℝ
  covB : ℝ → ℝ
  covC : ℝ → ℝ
  u_mem : RepresentsIn (F.restrictScalars ℂ) meanU
  v_mem : RepresentsIn (F.restrictScalars ℂ) meanV
  a_mem : RepresentsIn (F.restrictScalars ℂ) covA
  b_mem : RepresentsIn (F.restrictScalars ℂ) covB
  c_mem : RepresentsIn (F.restrictScalars ℂ) covC

variable {a : ℝ} {F : IntermediateField (RationalParameter a) (At a)}

def GaussianMenuEntry.agrees (entry : GaussianMenuEntry a F) (C : GaussianCurve) (s t : ℝ) : Prop :=
  entry.meanU t = C.u s ∧ entry.meanV t = C.v s ∧ entry.covA t = C.a s ∧
    entry.covB t = C.b s ∧ entry.covC t = C.c s

private theorem precision_from_covariance (C : GaussianCurve) (s : ℝ) :
    let d := C.a s * C.c s - (C.b s)^2
    C.c s / d = C.p s ∧ (0 - C.b s)/d = C.q s ∧ C.a s/d = C.r s := by
  dsimp only
  have pos := (C.positive s).inv
  rw [Matrix.inv_eq_left_inv (C.inverse s)] at pos
  have hn : C.a s * C.c s - (C.b s)^2 ≠ 0 := by
    simpa [sym2, Matrix.det_fin_two, sq] using pos.det_pos.ne'
  have h (i j : Fin 2) := congrFun (congrFun (C.inverse s) i) j
  have h₁ := h 0 0
  have h₂ := h 1 0
  have h₃ := h 0 1
  have h₄ := h 1 1
  simp [sym2,Matrix.mul_apply,Fin.sum_univ_succ] at h₁ h₂ h₃ h₄
  simp only [div_eq_iff hn]
  exact ⟨by grobner,by grobner,by grobner⟩

private theorem represent_ultra {f g : ℝ → ℝ} (h : RepresentsIn (F.restrictScalars ℂ) f)
    (he : f =ᶠ[(pointFilter a : Filter ℝ)] g) : ∃ v : F, meromorphicMap a v = realValue a g := by
  obtain ⟨v,hv⟩ := represents a F h
  exact ⟨v,hv.trans (Germ.coe_eq.mpr (he.mono fun _ eq ↦ congrArg Complex.ofReal eq))⟩

/-- A single candidate agreeing on the ultrafilter determines all entries of
the lift apart from its hidden skew. The candidate itself only supplies the
two means and three covariance entries. -/
theorem GaussianMenuEntry.liftValue_of_agrees (entry : GaussianMenuEntry a F)
    (C : ℝ → GaussianCurve) (s : ℝ → ℝ)
    (agree : ∀ᶠ t in (pointFilter a : Filter ℝ), entry.agrees (C t) (s t) t) : GaussianLiftValue F C s := by
  let d := fun t ↦ entry.covA t * entry.covC t - (entry.covB t)^2
  have hd : RepresentsIn (F.restrictScalars ℂ) d := (entry.a_mem.mul entry.c_mem).sub (entry.b_mem.pow 2)
  have hpq : ∀ᶠ t in (pointFilter a : Filter ℝ),
      entry.covC t / d t = (C t).p (s t) ∧ (0 - entry.covB t)/d t = (C t).q (s t) ∧
      entry.covA t / d t = (C t).r (s t) := by
    filter_upwards [agree] with t H
    obtain ⟨_,_,hA,hB,hC⟩ := H
    simpa only [d,hA,hB,hC] using precision_from_covariance (C t) (s t)
  obtain ⟨P,eP⟩ := represent_ultra (entry.c_mem.div hd) (hpq.mono fun _ h ↦ h.1)
  obtain ⟨Q,eQ⟩ := represent_ultra (((RepresentsIn.const _ 0).sub entry.b_mem).div hd) (hpq.mono fun _ h ↦ h.2.1)
  obtain ⟨R,eR⟩ := represent_ultra (entry.a_mem.div hd) (hpq.mono fun _ h ↦ h.2.2)
  obtain ⟨A,eA⟩ := represent_ultra entry.a_mem (agree.mono fun _ h ↦ h.2.2.1)
  obtain ⟨B,eB⟩ := represent_ultra entry.b_mem (agree.mono fun _ h ↦ h.2.2.2.1)
  obtain ⟨D,eD⟩ := represent_ultra entry.c_mem (agree.mono fun _ h ↦ h.2.2.2.2)
  obtain ⟨U,eU⟩ := represent_ultra entry.u_mem (agree.mono fun _ h ↦ h.1)
  obtain ⟨V,eV⟩ := represent_ultra entry.v_mem (agree.mono fun _ h ↦ h.2.1)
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
  · unfold FamilyLift HorizontalMetric.GaussianCurve.matrixLift
    rw [matrixValue_lift]
    unfold Midpoint.Coordinates.liftOver
    change _ = lift (meromorphicMap a P) (meromorphicMap a Q) (meromorphicMap a R)
      (meromorphicMap a A) (meromorphicMap a B) (meromorphicMap a D)
      (meromorphicMap a U) (meromorphicMap a V) _
    rw [eP,eQ,eR,eA,eB,eD,eU,eV]

/-- A pointwise finite menu selects one complete five-coordinate output
in the fixed ultrafilter. Different menu entries may use different fields. -/
theorem finite_gaussian_menu_lift {ι : Type*} [Finite ι]
    (fields : ι → IntermediateField (RationalParameter a) (At a))
    (entries : (i : ι) → GaussianMenuEntry a (fields i)) (C : ℝ → GaussianCurve) (s : ℝ → ℝ)
    (hm : ∀ᶠ t in 𝓝[≠] a, ∃ i, (entries i).agrees (C t) (s t) t) :
    ∃ i, GaussianLiftValue (fields i) C s := by
  obtain ⟨i,hi⟩ := (Ultrafilter.eventually_exists_iff (f := pointFilter a)).mp
    (hm.filter_mono (Ultrafilter.of_le _))
  exact ⟨i,(entries i).liftValue_of_agrees C s hi⟩

end
end GaussianEndpoint
