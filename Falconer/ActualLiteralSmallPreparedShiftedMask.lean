import Falconer.ActualLiteralSmallPreparedClassGeometry
import Falconer.ActualLiteralOuterClassGeometryPacketShiftedVarying
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
set_option maxHeartbeats 2000000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
/-- Actual small original pair shell from the physical class energy
provider, with the exact same root cube, class sets, tests, cutoff,
rounded slack, cap-filtered sets and literal outer rectangle masks.
The rate is derived, not an additional physical-shell hypothesis. -/
theorem actualLiteral_small_prepared_shifted_mask
    {d:ℕ} {L:Type*} (hd:0<d) (b:OrthonormalBasis (Fin d) ℝ E)
    (Ψ:ℝ×(E×E)→ℝ) (e:ℝ) (he:0<e) (Φ:E×E→ℝ)
    (c:ℝ) (hc:0<c) (w:E×E→DirectionSphere E)
    (hOuter:ActualLiteralFixedOuterGeometryRule Ψ e Φ c hc w)
    (rShell:ℝ) (hrShell:0<rShell) (hShell:4*Real.sqrt d*rShell≤e/160)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμRoot:μ (closedBall (0:E) rShell)ᶜ=0) (hνRoot:ν (closedBall (0:E) rShell)ᶜ=0)
    (s err lam κ β σ₀ σbase:ℝ) (hs:(d:ℝ)/2<s) (herr:0<err) (hlam:0<lam)
    (hlam1:lam≤1) (hκ:0<κ) (hβ:0<β) (hsmall:β+(err+lam+κ)<(s-(d:ℝ)/2)/4)
    (hσ₀:0<σ₀) (hErrσ:err≤σ₀) (hlamσ:lam≤σ₀) (hσbase:σbase≤σ₀)
    (loss:ℕ) (hLoss:250*d+6≤loss)
    (hμ:FrostmanBound μ s) (hν:FrostmanBound ν s)
    (q:ℕ→ℕ) (σ:ℕ→ℝ) (rect:ℕ→Finset L) (Srect Trect:ℕ→L→Set E)
    (hSrect:∀ N l,l∈rect N→MeasurableSet (Srect N l)) (hTrect:∀ N l,l∈rect N→MeasurableSet (Trect N l))
    (hRctdis:∀ N i,i∈rect N→∀ j,j∈rect N→i≠j→Disjoint (Srect N i×ˢTrect N i) (Srect N j×ˢTrect N j))
    (Gs:ℕ→Set (E×E)) (hGsub:∀ N,Gs N⊆⋃ l∈rect N,Srect N l×ˢTrect N l)
    (wraw:E×E→E) (hSame:∀ N,∀ p∈Gs N,(w p:E)=wraw p)
    (K:ℝ≥0∞) (hK:K<⊤) (rate:ℝ) (hrate:0<rate) (Nprep:ℕ)
    (hσ:∀ N≥Nprep,σ₀≤σ N) (hq:∀ N,0<q N)
    (hG:∀ N,MeasurableSet (Gs N))
    (hCap:∀ N≥Nprep,radialCapEstimate
      (radialOriginalPinTest μ ν (fun x y=>wraw (x,y)) (fun y x=>wraw (x,y))) (Gs N) ((d:ℝ)/2) σbase N)
    (hGeom:∀ N≥Nprep,(μ.prod ν) ((⋃ l∈rect N,Srect N l×ˢTrect N l)\Gs N)≤K*ENNReal.ofReal (((2:ℝ)^N)^(-rate)))
    (pole:DirectionSphere E) (hw:Measurable w) (D:E×E→ℝ) (hD:Measurable D)
    (nθ:ℕ) {a b₀:ℝ} (ha:0<a) (hab:a≤b₀)
    (hSupp:∀ᵐ p ∂μ.prod ν,D p∈Icc a b₀)
    (ξ:ℝ) (hξ:2*ξ<β/2)
    (hrect:∀ N:ℕ,((rect (N+1)).card:ℝ)≤((2:ℝ)^(N+1))^ξ)
    (hPhysical:∀ C:FrostmanCube d,C.side=4*rShell→suffixPhysicalCentre b 0 C=0→
      suffixPhysicalCube b 0 C⊆closedBall (0:E) (e/160)→
      μ (suffixPhysicalCube b 0 C)=1→ν (suffixPhysicalCube b 0 C)=1→
      ∀ P:ActualLiteralOuterGeometryPacketVarying b 0 C μ ν Ψ e Φ (Real.sqrt d*C.side)
        s err lam κ β c (fun N=>2*(N:ℝ)+4) hc q σ
        (fun N=>⋃ l∈rect N,Srect N l×ˢTrect N l) Gs w,
      P.loss=loss→Nprep≤P.N₀→
      ∃ Nphysical:ℕ,∀ N≥Nphysical,∀ i∈(P.P N).ids,∀ j∈(P.Q N).ids,
        ∀ X Y:Set E,MeasurableSet X→MeasurableSet Y→
        let R:ℝ:=(2:ℝ)^N
        let A:=actualDyadicCenteredProfile N d ((P.P N).m i)
        let A':=actualDyadicCenteredProfile N d ((P.Q N).m j)
        let amp:=actualOuterRectangleAmplitude N b 0 C A A' (q N) (P.cut N i j)
          (P.F N i) (P.F' N j) pole w X Y
        (∫⁻ r in Icc (R/2) (2*R),‖shellPhysicalTargetAggregate
          (chargedOriginalClassLaw μ ((P.P N).X i))
          (chargedOriginalClassLaw ν ((P.Q N).X j)) D (fun p=>(amp p:ℂ)) nθ 1 r‖ₑ^2)≤
            ENNReal.ofReal (R^(-β/2))) :
    ActualVariablePreparedMaskShell (μ.prod ν) (shiftedPhysicalDistance D) nθ
      (fun N=>⋃ l∈rect N,Srect N l×ˢTrect N l) Gs := by
  obtain ⟨C,hSide,hCentre,hRoot,hμC,hνC,P,hLoss',hPrep⟩ :=
    actualLiteral_small_prepared_class_geometry hd b Ψ e he Φ c hc w hOuter rShell hrShell hShell μ ν hμRoot hνRoot
      s err lam κ β σ₀ σbase hs herr hlam hlam1 hκ hβ hsmall hσ₀ hErrσ hlamσ hσbase loss hLoss hμ hν
      q σ (fun N=>⋃ l∈rect N,Srect N l×ˢTrect N l) Gs wraw hSame K hK rate hrate Nprep hσ
      (fun N _=>hq N) (fun N _=>hG N) hCap hGeom
  obtain ⟨Nphysical,H⟩ := hPhysical C hSide hCentre hRoot hμC hνC P hLoss' hPrep
  apply actualLiteral_shifted_mask_of_outer_geometry_packet_varying b 0 C μ ν Ψ e Φ
    (Real.sqrt d*C.side) s err lam κ β c (fun N=>2*(N:ℝ)+4) hc q hq σ rect Srect Trect hSrect hTrect hRctdis
    Gs hG hGsub pole w hw P D hD nθ ha hab hSupp 1 (β/2) ξ (by norm_num) hξ hrect Nphysical
  intro n hn
  dsimp only
  intro i hi j hj l hl
  have hh := H (n+1) (by omega) i hi j hj (Srect (n+1) l) (Trect (n+1) l) (hSrect (n+1) l hl) (hTrect (n+1) l hl)
  simpa only [one_mul,neg_div] using hh
end
end Falconer
