import Falconer.ActualLiteralFarStationarySymbolArrays
import Falconer.ActualLiteralFarCriticalSwap
import Falconer.ActualLiteralDirectConversion
import Falconer.ActualLiteralFarPairJets

open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

/-- One fixed stationary family in normalized physical coordinates
gives the actual ambient coefficient arrays for any current unit-jet
original endpoint symbol. The parameter orientation is the reversed
physical pair, exactly matching the original phase difference.
Only off-diagonal points of the original class are used. -/
theorem actualLiteralFar_physical_symbol_arrays
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i n j K : ℕ)
    (sym : E×E→ℂ) (Class : Set E)
    {Ψ : ℝ×(E×E)→ℝ} {O B : Set E} {δ e r : ℝ}
    (hδ : 0 < δ) (he : 0 < e) (heδ : e∈Ioo (-δ) δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hOB : ∀ w:E,‖w‖=1→w∈O)
    (hr : closedBall (0:E) r⊆B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O×ˢB)))
    (hflat : ∀ q∈O,∀ x∈B,Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (F : E≃ᵐ E) (hF : ∀ x,e • F x=x)
    (hClass : ∀ x∈Class,F x∈closedBall (0:E) r)
    (hPhase : ∀ w:DirectionSphere E,∀ x∈Class,ctx.phase (w,x)=e*Ψ (e,(w,F x)))
    (hdiag : ∀ x∈Class,ctx.distance (x,x)=0)
    (C : Set (FixedFrameMorseParameter E))
    (hC : ({e}×ˢ retainedCompactSegments (closedBall (0:E) r) (2*r))⊆C)
    (D : FixedFrameMorseParameter E→ℝ)
    (hD : ∀ x∈Class,∀ y∈Class,x≠y→ctx.distance (x,y)=D (smoothPatchPhysicalMorseParameter e (y,x)))
    (hcrit : ∀ x∈Class,∀ y∈Class,x≠y→∀ w:E,‖w‖=1→
      let p := smoothPatchPhysicalMorseParameter e (y,x)
      zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0→w=(ctx.direction (x,y):E)∨w=-(ctx.direction (x,y):E))
    (cpos cneg : Fin K→FixedFrameMorseParameter E→(E→ℂ)→ℕ→ℂ)
    (hsupport : ∀ k p',p'∈C→∀ A l,∃ w:E,‖w‖=1∧
      zoomAngularGradient Ψ p'.1 ((w,p'.2.1),p'.2.2)=0∧
      (cpos k p' A l≠0→w∈tsupport A)∧(cneg k p' A l≠0→ -w∈tsupport A))
    (Bc W Tstat Ustat : ℝ) (hBc : 0≤Bc) (hW : 1≤W)
    (hcoef : ∀ p'∈C,∀ A:E→ℂ,ContDiff ℝ ∞ A→
      (∀ w:E,‖w‖=1→∀ k≤j+j,‖iteratedFDeriv ℝ k A w‖≤(2*W)^k)→
      ∀ l k,k≤j→‖cpos l p' A k‖≤Bc*(2*W)^(k+k) ∧ ‖cneg l p' A k‖≤Bc*(2*W)^(k+k))
    (hs : ∀ x,ContDiff ℝ ∞ (fun w:E=>sym (x,w)))
    (hj : ∀ x w:E,‖w‖=1→∀ k≤ max (j+j) (2*(j+1)+n+3),‖iteratedFDeriv ℝ k (fun q:E=>sym (x,q)) w‖≤W^k)
    (hpoly : ∀ p'∈C,0<p'.1→0<p'.2.2.1→∀ A:E→ℂ,ContDiff ℝ ∞ A→∀ R q:ℝ,
      0<R→4*max 1 Ustat≤R*D p'→0≤q→4*(2*W)^2/(R*D p')≤q→
      (∀ w:E,‖w‖=1→∀ k≤2*(j+1)+n+3,‖iteratedFDeriv ℝ k A w‖≤(2*W)^k)→
      ∀ t∈Icc (1/4:ℝ) 4,
      ‖(∫ w : DirectionSphere E,realPhaseExp (R*t*(p'.1*p'.2.2.1)) (zoomInversePhase Ψ p' w)*A w
          ∂(volume:Measure E).toSphere)-
       ∑ l:FarStationaryIndex K j,farStationaryTerm n (farStationaryOrder l) R (D p')
         (farStationarySign l) t (farStationaryCoeff (fun l k=>cpos l p' A k) (fun l k=>cneg l p' A k) l)‖≤Tstat*(2*W)^(n+3)*q^(j+1)) :
    ∃ A : E×E→FarStationaryIndex K j→ℂ,
      (∀ x,(∃ l,A x l≠0)→
        let amp := fun w:E=>sym (x.1,w)*conj (sym (x.2,w))
        (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp) ∧
      (∀ x l,‖A x l‖≤Bc*(2*W)^(farStationaryOrder l+farStationaryOrder l)) ∧
      (∀ x∈Class,∀ y∈Class,0<ctx.distance (x,y)→∀ R q : ℝ,0<R→4*max 1 Ustat≤R*ctx.distance (x,y)→0≤q→4*(2*W)^2/(R*ctx.distance (x,y))≤q→∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase sym R t (volume:Measure E).toSphere (x,y)-
          ∑ l,farStationaryTerm n (farStationaryOrder l) R (ctx.distance (x,y)) (farStationarySign l) t (A (x,y) l)‖≤Tstat*(2*W)^(n+3)*q^(j+1)) := by
  let X := {x : E×E | x.1∈Class ∧ x.2∈Class ∧ x.1≠x.2}
  let p := fun x:E×E=>smoothPatchPhysicalMorseParameter e (x.2,x.1)
  have hParam (x:E×E) (hx:x∈X) : (p x).1=e ∧ (p x).2.1=F x.2 ∧ (p x).2.1+(p x).2.2.1 • (p x).2.2.2=F x.1 ∧ 0<(p x).2.2.1 ∧ ‖(p x).2.2.2‖=1 := by
    have hne : F x.1≠F x.2 := fun h=>hx.2.2 (F.injective h)
    have H := farGraphPhysicalParameter_endpoints e he (F x.1) (F x.2) hne
    simp only [hF] at H
    exact H
  have hp (x:E×E) (hx:x∈X) : p x∈C ∧ 0<(p x).1 ∧ 0<(p x).2.2.1 := by
    have H := hParam x hx
    have hne : F x.1≠F x.2 := fun h=>hx.2.2 (F.injective h)
    have Hmem := farGraphPhysicalParameter_mem e he r (F x.1) (F x.2) (hClass _ hx.1) (hClass _ hx.2.1) hne
    simp only [hF] at Hmem
    exact ⟨hC ⟨by simp [H.1],Hmem⟩,H.1.symm ▸ he,H.2.2.2.1⟩
  have hph (x:E×E) (hx:x∈X) (w:DirectionSphere E) : ctx.phase (w,x.1)-ctx.phase (w,x.2)=((p x).1*(p x).2.2.1)*zoomInversePhase Ψ (p x) w := by
    have H := hParam x hx
    have hw : ‖(w:E)‖=1 := by simpa [mem_sphere,dist_zero_right] using w.property
    have heq := actualGraphPhysicalScalar_inverseSegment_eq hδ hO hB hcB hΨ hflat (p x)
      (H.1.symm ▸ heδ) (hOB _ hw) (H.2.1.symm ▸ hr (hClass _ hx.2.1)) (H.2.2.1.symm ▸ hr (hClass _ hx.1))
    rw [H.2.2.1,H.2.1,H.1] at heq
    rw [hPhase w _ hx.1,hPhase w _ hx.2.1]
    rw [H.1]
    exact heq
  have hJets (x:E×E) (w:E) (hw:‖w‖=1) (k:ℕ) (hk:k≤ max (j+j) (2*(j+1)+n+3)) :
      ‖iteratedFDeriv ℝ k (fun q:E=>sym (x.1,q)*conj (sym (x.2,q))) w‖≤(2*W)^k := by
    have H := shellStationarySymbol_product_jets
      (fun w:E=>sym (x.1,w)) (fun w:E=>sym (x.2,w))
      (hs x.1) (hs x.2) k (A:=1) (B:=1) (W:=W) zero_le_one zero_le_one hW w
      (fun l hl=>by simpa only [one_mul] using hj x.1 w hw l (hl.trans hk))
      (fun l hl=>by simpa only [one_mul] using hj x.2 w hw l (hl.trans hk)) k le_rfl
    simpa only [mul_one,mul_pow] using H
  obtain ⟨A,hA,hCoeff,hApprox⟩ := actualLiteralFar_stationary_symbol_arrays ctx a₀ t₀ a i n j K sym Ψ C p X cpos cneg hp
    (fun x hx w hw=>hcrit x.1 hx.1 x.2 hx.2.1 hx.2.2 w hw) hph D
    (fun x hx=>hD x.1 hx.1 x.2 hx.2.1 hx.2.2) hsupport Bc (2*W) Tstat Ustat hBc (by linarith)
    hcoef (fun x _=>(hs x.1).mul ((Complex.conjCLE : ℂ→L[ℝ] ℂ).contDiff.comp (hs x.2)))
    (fun x _=>hJets x) hpoly
  refine ⟨A,hA,hCoeff,?_⟩
  intro x hx y hy hd
  have hne : x≠y := by
    intro h
    subst y
    rw [hdiag x hx] at hd
    exact (lt_irrefl _ hd)
  exact hApprox (x,y) ⟨hx,hy,hne⟩
end
end Falconer
