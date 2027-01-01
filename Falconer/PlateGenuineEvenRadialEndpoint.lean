import Falconer.PlateGenuineCoordinateEndpoint
import Falconer.PlateGenuineReverseStartCollar
import Falconer.PlateAmbientFull
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
/-- From the same genuine metric spray collar, one-sided prepared
radial data at the integer/plate-assisted exponent require only the
original Frostman upper law, explicit numerical loss choices, and
the actual Ren lower estimate. The entire coordinate geometry is
instantiated before selecting any finite scale or retained relation. -/
theorem plateGenuine_even_radial_endpoint
    (coord : E≃L[ℝ] (Fin d→ℝ)) (hd : 0<d) (k : ℕ) (hk : 1≤k) (hde : d=2*k)
    {G : E→E→L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x∈U, ∀ v≠0, 0<⟪G x v,v⟫_ℝ)
    (hsym : ∀ x∈U, ∀ v w, ⟪G x v,w⟫_ℝ=⟪G x w,v⟫_ℝ)
    (x₀ : E) (hx₀ : x₀∈U) (S T : Set (E×E)) (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (x₀,0)∈S) (hT0 : (x₀,x₀)∈T)
    (Exp Log : E×E→E) (Ray : ℝ×(E×E)→E×E)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hr : ∀ p∈T, (p.1,Log p)∈S ∧ Exp (p.1,Log p)=p.2)
    (hl : ∀ z∈S, (z.1,Exp z)∈T ∧ Log (z.1,Exp z)=z.2)
    (hzero : ∀ x, (x,0)∈S → Exp (x,0)=x)
    (hscale : ∀ z∈S, ∀ t, |t|≤1 → (Ray (t,z)).1=Exp (scaleSprayVelocity t z))
    (hFlow : ∀ z∈S, Ray (0,z)=z ∧
      ∀ t∈Ioo (-2:ℝ) 2, (Ray (t,z)).1∈U ∧
        HasDerivAt (fun s=>(Ray (s,z)).1) (Ray (t,z)).2 t ∧
        HasDerivAt (fun s=>(Ray (s,z)).2)
          (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) :
    ∃ δ>0, ∀ (C D : FrostmanCube d) (P Z : Set E),
      IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z →
      Disjoint P Z → P⊆closedBall x₀ δ → Z⊆closedBall x₀ δ →
      (∀ y∈D.carrier,coord.symm y∈P) → (∀ x∈C.carrier,coord.symm x∈Z) →
      ∀ (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hroot : (μ.map coord) C.carrier=1) (hroot' : (ν.map coord) D.carrier=1)
      (rel : Set (E×E)) (hrel : 0<(μ.prod ν) rel)
      (vol : Measure E) [vol.IsAddHaarMeasure]
      (iso : E≃ₗᵢ[ℝ] RenGraphSampleSpace d)
      (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
      (volE : Measure (RenGraphSampleSpace d)) [volE.IsAddHaarMeasure]
      (volP : Measure (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)) [volP.IsAddHaarMeasure]
      {Kμ Kν s t : ℝ}
      (hKμ : 0≤Kμ) (hKν : 0≤Kν)
      (hFμ : ∀ y r,0<r → μ (closedBall y r)≤ENNReal.ofReal (Kμ*r^s))
      (hFν : ∀ y r,0<r → ν (closedBall y r)≤ENNReal.ofReal (Kν*r^s))
      (hs : (k:ℝ)<s) (hst : (k:ℝ)≤t) (hts : t<s) (hsd : s≤d) (hsmall : s<(k:ℝ)+1/2)
      (hdeep : ∀ q, s-1≤q → q<(k:ℝ) →
        ∃ t' εRen : ℝ,0≤t' ∧ t'≤t ∧ 0<εRen ∧
         ∀ M : ℝ,∃ ND : ℕ,∀ n≥ND,renGraphDualNiceLowerAt basis n k q t' (q-((k-1:ℕ):ℝ)) εRen 1 M),
      let Γ := (coord ⁻¹' C.carrier)×ˢ(coord ⁻¹' D.carrier)
      radialAvailable (μ.prod ν)
        (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)) Γ (k:ℝ) := by
  obtain ⟨δ₁,hδ₁,L,R,hL,hR,hLip,hInv,hbox,hrev⟩ :=
    plateGenuine_reverse_start_collar hU hG hp x₀ S T hS hT hS0 hT0 Exp Log Ray hExp hLog hRay hr hl hzero hscale hFlow
  obtain ⟨δ₂,hδ₂,hend⟩ := plateGenuine_coordinate_endpoint coord hd hU hG hp hsym x₀ hx₀ S T hS hT hS0 hT0
      Exp Log Ray hExp hLog hRay hr hl hzero hscale hFlow
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro C D P Z hP hZ hcP hcZ hsep hPs hZs hD hC μ ν iμ iν hroot hroot' rel hrel
    vol ivol iso basis volE ivolE volP ivolP Kμ Kν s t hKμ hKν hFμ hFν hs hst hts hsd hsmall hdeep Γ
  have hΓm : MeasurableSet Γ :=
    (C.carrier_measurable.preimage coord.continuous.measurable).prod (D.carrier_measurable.preimage coord.continuous.measurable)
  have hΓ : (μ.prod ν) Γ=1 := by
    dsimp [Γ]
    rw [Measure.prod_prod,←Measure.map_apply coord.continuous.measurable C.carrier_measurable,
      ←Measure.map_apply coord.continuous.measurable D.carrier_measurable,hroot,hroot',mul_one]
  have hΓc : (μ.prod ν) Γᶜ=0 := by
    rw [measure_compl hΓm (measure_ne_top _ _),hΓ,measure_univ,tsub_self]
  have hrelΓ : 0<(μ.prod ν) (rel∩Γ) := by
    have he : (μ.prod ν) (rel∩Γ)=(μ.prod ν) rel := by
      have H := measure_le_inter_add_diff (μ.prod ν) rel Γ
      have hdiff : (μ.prod ν) (rel\Γ)=0 := measure_mono_null (fun p hp=>hp.2) hΓc
      rw [hdiff,add_zero] at H
      exact le_antisymm (measure_mono inter_subset_left) H
    rw [he]; exact hrel
  let Fam := plateAmbientFull C D coord μ ν Log rel k hrelΓ
  have hPs' : P⊆closedBall x₀ δ₁ := hPs.trans (closedBall_subset_closedBall (min_le_left _ _))
  have hZs' : Z⊆closedBall x₀ δ₁ := hZs.trans (closedBall_subset_closedBall (min_le_left _ _))
  have hGbox (N : ℕ) : Fam.ΓN N⊆Z×ˢP := Fam.subset_box C D coord μ ν Log rel k 0 0 Z P hC hD N
  let K := max Kμ Kν
  have hK : 0≤K := hKμ.trans (le_max_left _ _)
  have hinit : ∀ N p r,radialDepthRadius N≤r → r≤1 →
      radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log) (Fam.ΓN N) p r≤
        ENNReal.ofReal ((3*K*(3*(L:ℝ)*(R:ℝ))^s)*r^(s-1)) := by
    intro N p r hr hr1
    apply radialLog_original_pin_start μ ν Exp Log (Fam.ΓN N) L R hL hR _ _ hK _ _ p r
      ((radialDepthRadius_pos N).trans_le hr) hr1
    · intro x hx
      rcases hx with ⟨y,hy⟩|⟨y,hy⟩
      · exact hLip x (hZs' (hGbox N hy).1)
      · exact hLip x (hPs' (hGbox N hy).2)
    · intro z hz
      have hpz := hGbox N hz
      have hne : z.1≠z.2 := fun he=>Set.disjoint_left.mp hsep hpz.2 (he ▸ hpz.1)
      exact ⟨hInv z.1 (hZs' hpz.1) z.2 (hPs' hpz.2) hne,
        hInv z.2 (hPs' hpz.2) z.1 (hZs' hpz.1) hne.symm⟩
    · intro y r hr
      exact (hFμ y r hr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · intro y r hr
      exact (hFν y r hr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have hkpred : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by simpa using (Nat.cast_sub (R:=ℝ) hk)
  have hN : 0≤s-1 := by linarith
  have hAvail := hend C D P Z hP hZ hcP hcZ hsep
      (hPs.trans (closedBall_subset_closedBall (min_le_right _ _)))
      (hZs.trans (closedBall_subset_closedBall (min_le_right _ _))) hD hC
      μ ν hroot hroot' rel k 0 0 Fam (by norm_num) (by norm_num) vol iso basis volE volP
      hKμ hKν hFμ hFν hN (by linarith : s-1≤(k:ℝ)) hst hts hsd (3*K*(3*(L:ℝ)*(R:ℝ))^s) hinit (by
        intro q hq hqτ
        obtain ⟨t',εRen,ht',htt',hεRen,hdeep'⟩ := hdeep q hq hqτ
        refine ⟨t',εRen,ht',htt',hεRen,Or.inr ⟨k-1,?_,?_,?_⟩⟩
        · rw [hkpred]; linarith
        · rw [Nat.sub_add_cancel hk]; exact hqτ
        · rw [Nat.sub_add_cancel hk]; exact hdeep')
  exact hAvail
end
end FrostmanCube
end Falconer
