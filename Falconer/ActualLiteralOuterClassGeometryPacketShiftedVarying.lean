import Falconer.ActualLiteralOuterClassGeometryPacketVarying
import Falconer.ActualOuterShiftedMaskFromEventualPhysicalShells
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal
namespace Falconer
noncomputable section
set_option maxHeartbeats 2000000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Complete the actual outer masked-shell constructor from the
literal geometry packet: only the per-class physical energy remains.
No independent bad-rate or test realization premise is needed. -/
theorem actualLiteral_shifted_mask_of_outer_geometry_packet_varying
    {d:ℕ} [Nontrivial E] {L:Type*}
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Ψ:ℝ×(E×E)→ℝ) (a:ℝ) (Φ:E×E→ℝ) (Bfull s err lam κ β c:ℝ) (J:ℕ→ℝ)
    (hc:0<c) (q:ℕ→ℕ) (hq:∀ n,0<q n) (σ:ℕ→ℝ)
    (rect:ℕ→Finset L) (Srect Trect:ℕ→L→Set E)
    (hSrect:∀ n j,j∈rect n→MeasurableSet (Srect n j))
    (hTrect:∀ n j,j∈rect n→MeasurableSet (Trect n j))
    (hRctdis:∀ n i,i∈rect n→∀ j,j∈rect n→i≠j→Disjoint (Srect n i×ˢTrect n i) (Srect n j×ˢTrect n j))
    (Gs:ℕ→Set (E×E)) (hGs:∀ n,MeasurableSet (Gs n))
    (hGsub:∀ n,Gs n⊆⋃ j∈rect n,(Srect n j×ˢTrect n j))
    (pole:DirectionSphere E) (w:E×E→DirectionSphere E) (hw:Measurable w)
    (P:ActualLiteralOuterGeometryPacketVarying b o C μ ν Ψ a Φ Bfull s err lam κ β c J hc q σ
      (fun n=>⋃ j∈rect n,(Srect n j×ˢTrect n j)) Gs w)
    (D:E×E→ℝ) (hD:Measurable D)
    (nθ:ℕ) {c₀ d₀:ℝ} (hc₀:0<c₀) (hd₀:c₀≤d₀)
    (hSupport:∀ᵐ x ∂μ.prod ν,D x∈Icc c₀ d₀)
    (Bc γ ξ:ℝ) (hBc:0≤Bc) (hξ:2*ξ<γ)
    (hrect:∀ n:ℕ,((rect (n+1)).card:ℝ)≤((2:ℝ)^(n+1))^ξ)
    (Nphysical:ℕ) (hPhysical:∀ n:ℕ,Nphysical≤n→let k:=n+1;∀ i∈(P.P k).ids,∀ j∈(P.Q k).ids,∀ l∈rect k,
      let R:ℝ:=(2:ℝ)^k
      let A:=actualDyadicCenteredProfile k d ((P.P k).m i)
      let A':=actualDyadicCenteredProfile k d ((P.Q k).m j)
      let amp:=actualOuterRectangleAmplitude k b o C A A' (q k) (P.cut k i j)
        (P.F k i) (P.F' k j) pole w (Srect k l) (Trect k l)
      (∫⁻ r in Icc (R/2) (2*R),‖shellPhysicalTargetAggregate
        (chargedOriginalClassLaw μ ((P.P k).X i))
        (chargedOriginalClassLaw ν ((P.Q k).X j)) D (fun p=>(amp p:ℂ)) nθ 1 r‖ₑ^2)≤
          ENNReal.ofReal (Bc*R^(-γ))) :
    ActualVariablePreparedMaskShell (μ.prod ν) (shiftedPhysicalDistance D) nθ
      (fun n=>⋃ j∈rect n,(Srect n j×ˢTrect n j)) Gs := by
  let η:=fun n:ℕ=>ENNReal.ofReal (((2:ℝ)^n)^(-σ n))
  have hη:∀ n,η n<⊤ := fun _=>ENNReal.ofReal_lt_top
  exact actual_outer_shifted_mask_from_eventual_physical_shells μ ν b o C D hD
    (fun n=>(P.P n).ids) (fun n=>(P.Q n).ids) (fun n=>(P.P n).X) (fun n=>(P.Q n).X)
    (fun n i hi=>(P.class_left n i hi).1) (fun n i hi=>(P.class_right n i hi).1)
    (fun n i hi=>(P.class_left n i hi).2) (fun n i hi=>(P.class_right n i hi).2)
    P.disjoint_left P.disjoint_right
    (fun n i=>actualDyadicCenteredProfile n d ((P.P n).m i))
    (fun n j=>actualDyadicCenteredProfile n d ((P.Q n).m j))
    q hq P.cut P.cut_upper P.F P.F' P.good_left P.good_right pole w hw rect Srect Trect
    hSrect hTrect hRctdis Gs hGs hGsub η η P.fibre_left P.fibre_right nθ hc₀ hd₀ hSupport
    P.Ac Bc P.rate γ ξ P.Ac_nonneg hBc P.rate_pos hξ (max P.N₀ Nphysical) hη hη
    (fun n hn=>P.bad_rate n ((le_max_left _ _).trans hn)) hrect
    (fun n hn=>hPhysical n ((le_max_right _ _).trans hn))
end
end Falconer
