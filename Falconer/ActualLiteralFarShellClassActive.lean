import Falconer.ActualLiteralNamedFarShellSelect
import Falconer.ActualLiteralNearClassGraphEq

open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- Pay the actual near-split far remainder by exact true internal
bands and one selected original positive child. The original parent
normalization and model masses are literally those of the same
lifted context. Select the maximum weighted child energy (rather
than maximum raw D when depths vary). The only residual input is
the explicit sum of true band errors. -/
theorem actualLiteralLiftedFar_shell_select_active_class
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (mProf : ℕ→ℝ) (hModel : ctx.mass=actualDyadicModelMass N mProf)
    (hProfile : ctx.profile=actualDyadicCenteredProfile N d mProf) (hN : 0<N)
    (a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool)) (u₁ u₂ : ActualLiteralLiftedEndpoint E V)
    (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
    (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
    (hm₁ : Measurable (u₁.symbol ctx a₀ t₀ a i)) (hm₂ : Measurable (u₂.symbol ctx a₀ t₀ a i))
    (hb₁ : ∀ x (w : DirectionSphere E), ‖u₁.symbol ctx a₀ t₀ a i (x,w)‖≤1)
    (hb₂ : ∀ x (w : DirectionSphere E), ‖u₂.symbol ctx a₀ t₀ a i (x,w)‖≤1)
    (Class : Set E) (hClass : MeasurableSet Class) (hclass : ∀ᵐ x∂ctx.measure,x∈Class)
    {S : Set E} (hS : MeasurableSet S) (F G : E≃ᵐ E)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (e m : ℝ) (hm : 0 < m)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(e,(w,x))∈U)
    (o₁ o₂ : E) {h : ℝ} (hh : 0<h) (k : ℕ) (s₁ s₂ : Finset (Fin d→ℤ))
    (lo hi : ℕ) (hlohi : lo≤hi)
    (hlower : (2:ℝ)^(-((hi+1:ℕ):ℝ))≤((k:ℝ)-2*d)*h)
    (depth : ℕ→ℕ) (hdepth : ∀ j∈Finset.Icc lo hi,a<depth j ∧ depth j<v)
    (good : List (Fin d→Bool)→List (Fin d→Bool)→Prop)
    (loss η err : ℝ) (Err : ℕ→ℝ≥0∞) (herr : 0≤err)
    (hcount : ((Finset.Icc lo hi).card:ℝ)≤((2:ℝ)^N)^η)
    (hErr : ENNReal.ofReal (((2:ℝ)^N)^((d:ℝ)*((v:ℝ)/N-(a:ℝ)/N))/(ctx.mass a)^4)*
      (∑ j∈Finset.Icc lo hi,Err j)≤ENNReal.ofReal err) :
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let R := (2:ℝ)^v
    let B₁ := u₁.symbol ctx a₀ t₀ a i
    let B₂ := u₂.symbol ctx a₀ t₀ a i
    let α := (volume : Measure E).toSphere
    let C := fun (j : NearShellGridPair d) z=>actualGraphChild Ψ e R
      (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o₁ h X j.1))
      (shellGraphCellMeasure S G ctx.measure (nearShellCell ctx.basis o₂ h Y j.2))
      (shellGraphCellSymbol S F B₁) (shellGraphCellSymbol S G B₂) z/(m:ℂ)
    ∀ (hXS : ∀ x∈X∩Class,F x∈S) (hYS : ∀ y∈Y∩Class,G y∈S)
      (hP₁ : ∀ w : DirectionSphere E,∀ x∈X∩Class,ctx.phase (w,x)=e*Ψ (e,(w,F x)))
      (hP₂ : ∀ w : DirectionSphere E,∀ y∈Y∩Class,ctx.phase (w,y)=e*Ψ (e,(w,G y)))
      (hupper : ∀ z∈actualNamedFarFineUnion ctx.basis o₁ o₂ h k X Y s₁ s₂,
        actualFarInternalMax z≤(2:ℝ)^(-(lo:ℝ)))
      (hBand : ∀ j∈Finset.Icc lo hi,∃ Z≥(0:ℝ),
        (Z=0 ∨ ∃ P' Q' : List (Fin d→Bool),P'.length=depth j∧Q'.length=depth j∧
          ((P'.take a=P∧Q'.take a=P)∨(P'.take a=Q∧Q'.take a=Q))∧good P' Q'∧Z=ctx.positiveEnergy (depth j) v (i+1) P' Q')∧
        actualLiteralFarBandKernel ctx a₀ t₀ a v i u₁ u₂ P Q j≤
          actualLiteralFarBandLead ctx mProf a (depth j) v loss*ENNReal.ofReal Z+Err j),
      ∃ j∈Finset.Icc lo hi,∃ Z≥(0:ℝ),
      (Z=0∨∃ P' Q' : List (Fin d→Bool),
        let child : ActualLiteralFullState E V d := .raw (.positive (depth j) v (i+1) P' Q')
        child.valid ∧ good P' Q' ∧ ((P'.take a=P∧Q'.take a=P)∨(P'.take a=Q∧Q'.take a=Q)) ∧
        ActualNamedStep ctx.profile ctx.q ctx.s N
          (ActualLiteralFullState.frame (.lifted a₀ t₀ a v i P Q u₁ u₂)) child.frame .far ∧
        Z=ctx.fullEnergy child) ∧
      (R/(2:ℝ)^a)^d*(m/(ctx.mass a*ctx.mass a))^2*
        ‖∫ z,farShellTerm ctx.basis o₁ o₂ h k s₁ s₂ (fun j=>C j z) ∂actualGraphParameterMeasure (α.prod α)‖ ≤
      ((2:ℝ)^N)^(-2*(ctx.profile (depth j)-ctx.profile a)+loss+η)*
        Z+err := by
  dsimp only
  intro hXS hYS hP₁ hP₂ hupper hBand
  let R₀ := (2:ℝ)^N
  let B := Finset.Icc lo hi
  let Echild := fun j : B=>Classical.choose (hBand j j.property)
  have HE (j:B) := Classical.choose_spec (hBand j j.property)
  let AA := fun j=>ctx.profile (depth j)-ctx.profile a
  let weight := fun j : B=>R₀^(-2*AA j+loss)*Echild j
  haveI : Nonempty B := ⟨⟨lo,Finset.mem_Icc.mpr ⟨le_rfl,hlohi⟩⟩⟩
  obtain ⟨j,hj,hmax⟩ := (Finset.univ : Finset B).exists_max_image weight Finset.univ_nonempty
  have hd := hdepth j j.property
  refine ⟨j,j.property,Echild j,(HE j).1,?_,?_⟩
  · rcases (HE j).2.1 with hzero|⟨P',Q',hP',hQ',hp,hgood,hE⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨P',Q',⟨hP',hQ',hd.2.le⟩,hgood,hp,
        ActualNamedStep.far hwidth hv ha₀ hvt hslack hsplit hd.1 hd.2,hE⟩
  ·
    have hR : 0<R₀ := by dsimp [R₀]; positivity
    have hR1 : 1≤R₀ := one_le_pow₀ (by norm_num)
    have hM (a : ℕ) : 0<ctx.mass a := by rw [hModel]; unfold actualDyadicModelMass; positivity
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let I := fun j=>mProf (depth j)-mProf a
    let Lead := fun j=>if h : j∈B then actualLiteralFarBandLead ctx mProf a (depth j) v loss*ENNReal.ofReal (Echild ⟨j,h⟩) else 0
    let Z := fun j=>if h : j∈B then ENNReal.ofReal (Echild ⟨j,h⟩) else 0
    have hMv : R₀^((v:ℝ)/N)=(2:ℝ)^v := actualDyadicSlack_eq N v hN
    have hMa : R₀^((a:ℝ)/N)=(2:ℝ)^a := actualDyadicSlack_eq N a hN
    have hBand' : ∀ j∈B,actualLiteralFarBandKernel ctx a₀ t₀ a v i u₁ u₂ P Q j≤Lead j+Err j := by
      intro q hq
      simpa only [Lead,dif_pos hq] using (HE ⟨q,hq⟩).2.2
    have hAA (j : ℕ) : AA j=I j-(d:ℝ)*((depth j:ℝ)/N-(a:ℝ)/N)/2 := by
      dsimp [AA,I]
      rw [hProfile]
      unfold actualDyadicCenteredProfile
      ring
    have hRatio (j : ℕ) : ctx.mass (depth j)/ctx.mass a≤R₀^(-I j+(0:ℝ)) := by
      rw [hModel]
      unfold actualDyadicModelMass
      rw [←Real.rpow_sub hR]
      exact le_of_eq (by congr 1; dsimp [I]; ring)
    have hLead (j : ℕ) (hj : j∈B) : Lead j≤ENNReal.ofReal
        (1*R₀^(2*I j+loss)*R₀^(-((d:ℝ)-1)*((v:ℝ)/N-(depth j:ℝ)/N))*(ctx.mass (depth j))^4*
          R₀^(-((v:ℝ)/N-(depth j:ℝ)/N)))*Z j := by
      simp [Lead,Z,hj,actualLiteralFarBandLead,I,R₀]
    have hupper' (p) (hp:p∈actualNamedFarFineUnion ctx.basis o₁ o₂ h k (X∩Class) (Y∩Class) s₁ s₂) :
        actualFarInternalMax p≤(2:ℝ)^(-(lo:ℝ)) := by
      apply hupper
      obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp hp
      refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
      exact ⟨⟨⟨hz'.1.1.1.1,hz'.1.1.2⟩,⟨hz'.1.2.1.1,hz'.1.2.2⟩⟩,
        ⟨⟨hz'.2.1.1.1,hz'.2.1.2⟩,⟨hz'.2.2.1.1,hz'.2.2.2⟩⟩⟩
    have H := shellNamedFar_profile_bound hS F G ctx.measure (X∩Class) (Y∩Class)
      ((suffixPhysicalCube_measurable _ _ _).inter hClass) ((suffixPhysicalCube_measurable _ _ _).inter hClass) hXS hYS hU hΨ
      e m (ctx.mass a) R₀ ((v:ℝ)/N) ((a:ℝ)/N) hm (hM a) hR1 hdom
      ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i) hm₁ hm₂ hb₁ hb₂ hP₁ hP₂
      ctx.basis o₁ o₂ hh k s₁ s₂ lo hi hlohi hlower hupper'
      (fun j=>(depth j:ℝ)/N) I AA (fun _=>loss) (fun _=>0) (fun _=>1) (fun j=>ctx.mass (depth j))
      Lead Err Z (fun q hq=>by
        rw [hMv]
        refine (lintegral_mono' (Measure.restrict_mono_set _ (show (((X∩Class)×ˢ(X∩Class))×ˢ((Y∩Class)×ˢ(Y∩Class)))∩actualFarDyadicBand q⊆
          ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand q from
          fun p hp=>⟨⟨⟨hp.1.1.1.1,hp.1.1.2.1⟩,⟨hp.1.2.1.1,hp.1.2.2.1⟩⟩,hp.2⟩)) le_rfl).trans ?_
        exact hBand' q hq)
      (fun _ _=>zero_le_one) (fun j _=>(hM (depth j)).le) (fun j _=>hAA j) (fun j _=>hRatio j) hLead
    dsimp only at H
    rw [hMv,hMa] at H
    simp_rw [shellGraphCellMeasure_near_class_inter S F ctx.measure X Class ctx.basis o₁ h _ hclass,
      shellGraphCellMeasure_near_class_inter S G ctx.measure Y Class ctx.basis o₂ h _ hclass] at H
    simp only [one_mul,mul_zero,add_zero] at H
    have hsum : (∑ q∈B,ENNReal.ofReal (R₀^(-2*AA q+loss))*Z q) ≤
        ENNReal.ofReal (R₀^(-2*AA j+loss+η)*Echild j) := by
      calc
        _ ≤ ∑ q∈B, ENNReal.ofReal (weight j) := by
          apply Finset.sum_le_sum
          intro q hq
          rw [show Z q=ENNReal.ofReal (Echild ⟨q,hq⟩) by simp [Z,hq],←ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
          exact ENNReal.ofReal_le_ofReal (hmax ⟨q,hq⟩ (Finset.mem_univ _))
        _ = ENNReal.ofReal ((B.card:ℝ)*weight j) := by
          rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have wnon : 0≤weight j := mul_nonneg (Real.rpow_nonneg hR.le _) (HE j).1
          calc
            _ ≤ R₀^η*weight j := mul_le_mul_of_nonneg_right hcount wnon
            _ = _ := by dsimp [weight]; rw [←mul_assoc,←Real.rpow_add hR]; congr 2; ring
    have hmain := H.trans (add_le_add hsum hErr)
    have hNon : 0≤R₀^(-2*AA j+loss+η)*Echild j := mul_nonneg (Real.rpow_nonneg hR.le _) (HE j).1
    rw [←ENNReal.ofReal_add hNon herr] at hmain
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hNon herr)).mp hmain

end
end Falconer
