import Falconer.ActualIntrinsicNamedABRules
open Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]

/-- The two named A rules coincide if their phases agree at the
actual fixed cell scale on the whole permitted test family. -/
theorem ActualNamedAHighRule.congr_phase (n j:ℕ)
    (ε d₀ Cinv Cgeom:ℝ) (N:ℕ) (e:Fin N→E) (T:Fin N→EuclideanSpace ℝ (Fin n)→ₗᵢ[ℝ] E)
    (S:Fin N→ℕ→Finset (ZoomInverseWord (EuclideanSpace ℝ (Fin n))))
    (η:Fin N→E→ℝ) (L:Fin N→(ℝ×EuclideanSpace ℝ (Fin n))≃L[ℝ] E)
    (Md:ℝ) (w₀:FixedFrameMorseParameter E→E) (Φ Φ':ℝ→E×E→ℝ)
    (D:FixedFrameMorseParameter E→ℝ) (Ptest:Set (ℝ×ℝ×E×E)) (K:Set (FixedFrameSegment E)) (Rloc:ℝ)
    (hEq:∀ p∈Ptest,Φ' p.1=Φ p.1)
    (HA:ActualNamedAHighRule n j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ D Ptest K Rloc) :
    ActualNamedAHighRule n j ε d₀ Cinv Cgeom N e T S η L Md w₀ Φ' D Ptest K Rloc := by
  intro p hp
  rw [hEq p hp]
  exact HA p hp

/-- A Borel phase extension of the genuine fixed physical phase.
At the only permitted physical cell scale e it is literally the
old phase everywhere, not just on the compact collar. Other scales
are used solely to fill an unused total-family interface. -/
def actualLiteralOuterFixedPhaseExtension (e:ℝ) (Φ:E×E→ℝ)
    (Ψ:ℝ×(E×E)→ℝ) (O:Set E) (a:ℝ) : E×E→ℝ :=
  if a=e then Φ else
    (O×ˢball (0:E) (9*(a/80))).piecewise
      (fun z=>a*Ψ (a,(z.1,a⁻¹ • z.2))) (fun _=>0)

theorem actualLiteralOuterFixedPhaseExtension_at
    (e:ℝ) (Φ:E×E→ℝ) (Ψ:ℝ×(E×E)→ℝ) (O:Set E) :
    actualLiteralOuterFixedPhaseExtension e Φ Ψ O e=Φ := by
  simp [actualLiteralOuterFixedPhaseExtension]

theorem actualLiteralOuterFixedPhaseExtension_family
    (e ε:ℝ) (Φ:E×E→ℝ) (Ψ:ℝ×(E×E)→ℝ) (O:Set E)
    (hO:IsOpen O) (hΨ:ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε×ˢ(O×ˢball (0:E) (1/4))))
    (hΦ:Measurable Φ)
    (hNorm:∀ w x,w∈O→x∈ball (0:E) (9*(e/80))→Φ (w,x)=e*Ψ (e,(w,e⁻¹ • x))) :
    ∀ a∈Ioo 0 ε,Measurable (actualLiteralOuterFixedPhaseExtension e Φ Ψ O a) ∧
      ∃ Φraw:E×E→ℝ,EqOn (actualLiteralOuterFixedPhaseExtension e Φ Ψ O a) Φraw (O×ˢball (0:E) (9*(a/80))) ∧
        (∀ w x,w∈O→x∈ball (0:E) (9*(a/80))→Φraw (w,x)=a*Ψ (a,(w,a⁻¹ • x))) := by
  intro a ha
  classical
  by_cases h:a=e
  · subst a
    rw [actualLiteralOuterFixedPhaseExtension_at]
    exact ⟨hΦ,Φ,Set.eqOn_refl _ _,hNorm⟩
  · let raw := fun z:E×E=>a*Ψ (a,(z.1,a⁻¹ • z.2))
    let D := O×ˢball (0:E) (9*(a/80))
    have hD : MeasurableSet D := (hO.prod isOpen_ball).measurableSet
    have hmap : MapsTo (fun z:E×E=>(a,(z.1,a⁻¹ • z.2))) D
        (Ioo (-ε) ε×ˢ(O×ˢball (0:E) (1/4))) := by
      intro z hz
      refine ⟨⟨by linarith only [ha.1,ha.2],ha.2⟩,hz.1,?_⟩
      have hx:‖z.2‖<9*(a/80) := by simpa only [mem_ball,dist_zero_right] using hz.2
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha.1)]
      calc
        _ < a⁻¹*(9*(a/80)) := mul_lt_mul_of_pos_left hx (inv_pos.mpr ha.1)
        _ = 9/80 := by field_simp [ha.1.ne']
        _ < _ := by norm_num
    have hcont : ContinuousOn raw D := continuousOn_const.mul
      (hΨ.continuousOn.comp (continuous_const.prodMk (continuous_fst.prodMk (continuous_const.smul continuous_snd))).continuousOn hmap)
    rw [actualLiteralOuterFixedPhaseExtension,if_neg h]
    refine ⟨hcont.measurable_piecewise continuousOn_const hD,raw,?_,?_⟩
    · intro z hz
      exact Set.piecewise_eq_of_mem D raw (fun _=>0) hz
    · intro w x hw hx
      rfl
end
end Falconer
