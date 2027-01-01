import Falconer.PlateGenuineReverseStartCollar
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal ContDiff InnerProductSpace
namespace Falconer
namespace FrostmanCube
noncomputable section
set_option maxHeartbeats 1500000
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (E→L[ℝ] E)] [BorelSpace (E→L[ℝ] E)]
/-- The actual diffuse ambient plate family and its starting
directional caps follow from one genuine smooth metric spray collar.
The geometric reverse identity, norm separation, and starting cap
hypothesis are derived, as are the strict initial/late exponents and
the arbitrarily small prescribed rectangle-complexity exponent. -/
theorem plateActualDiffuse_genuine_ambient_start
    {G : E→E→L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x∈U, ∀ v≠0, 0<⟪G x v,v⟫_ℝ)
    (x₀ : E) (S T : Set (E×E)) (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (x₀,0)∈S) (hT0 : (x₀,x₀)∈T)
    (Exp Log : E×E→E) (Ray : ℝ×(E×E)→E×E)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hr : ∀ p∈T, (p.1,Log p)∈S ∧ Exp (p.1,Log p)=p.2)
    (hl : ∀ z∈S, (z.1,Exp z)∈T ∧ Log (z.1,Exp z)=z.2)
    (hzero : ∀ x, (x,0)∈S → Exp (x,0)=x)
    (hscale : ∀ z∈S, ∀ t, |t|≤1 → (Ray (t,z)).1=Exp (scaleSprayVelocity t z))
    (hF : ∀ z∈S, Ray (0,z)=z ∧
      ∀ t∈Ioo (-2:ℝ) 2, (Ray (t,z)).1∈U ∧
        HasDerivAt (fun s=>(Ray (s,z)).1) (Ray (t,z)).2 t ∧
        HasDerivAt (fun s=>(Ray (s,z)).2)
          (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) :
    ∃ δ>0, ∀ (C D : FrostmanCube d) (coord : E≃L[ℝ] (Fin d→ℝ))
    (X Y : Set E) (hX : IsCompact X) (hY : IsCompact Y)
    (hcX : Convex ℝ X) (hcY : Convex ℝ Y)
    (hsep : Disjoint X Y) (hXs : X⊆closedBall x₀ δ) (hYs : Y⊆closedBall x₀ δ)
    (hCX : ∀ x∈C.carrier,coord.symm x∈X) (hDY : ∀ y∈D.carrier,coord.symm y∈Y)
    (ξ η : Measure E) [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]
    (hξ : (ξ.map coord) C.carrier=1) (hη : (η.map coord) D.carrier=1)
    (hξX : ξ Xᶜ=0) (hηY : η Yᶜ=0)
    (k : ℕ) (hk : 1≤k) (s Lξ Lη : ℝ)
    (hs : 1≤s) (hsdim : s≤(Module.finrank ℝ E:ℝ))
    (hgap : 0<s-(k:ℝ)+1) (hLξ : 0≤Lξ) (hLη : 0≤Lη)
    (hFξ : ∀ y r, 0≤r → ξ (closedBall y r)≤ENNReal.ofReal (Lξ*r^s))
    (hFη : ∀ y r, 0≤r → η (closedBall y r)≤ENNReal.ofReal (Lη*r^s))
    (hdiff : ∀ x∈Y, ∀ H : Submodule ℝ E, Module.finrank ℝ H=k →
      ξ ((fun v=>Exp (x,v)) '' ({v | (x,v)∈S}∩H))=0)
    (hdiff' : ∀ x∈X, ∀ H : Submodule ℝ E, Module.finrank ℝ H=k →
      η ((fun v=>Exp (x,v)) '' ({v | (x,v)∈S}∩H))=0)
    (rel : Set (E×E)) (hrel : 0<(ξ.prod η) rel)
    (rectBudget : ℝ) (hrect : 0<rectBudget),
    ∃ omegaVal b : ℝ, 0<omegaVal ∧ omegaVal≤1 ∧ 0<b ∧ (d:ℝ)*omegaVal<rectBudget ∧
    ∃ Fam : PlateAmbientFamily C D coord ξ η Log rel k omegaVal b,
      (∀ N, ∃ I : Finset (PlateAddr d), (I.card:ℝ)≤((2:ℝ)^N)^rectBudget ∧
        ∃ A B : PlateAddr d→Set E, (∀ j∈I,MeasurableSet (A j) ∧ MeasurableSet (B j)) ∧
          Fam.ΓN N=⋃ j∈I,A j×ˢB j) ∧
      ∃ Cinit≥(0:ℝ), ∀ N p r, 0<r → r≤1 →
        radialOriginalPinTest ξ η (radialLogDirection Log) (radialLogDirection Log)
          (Fam.ΓN N) p r≤ENNReal.ofReal (Cinit*r^(s-1)) := by
  obtain ⟨δ,hδ,L,R,hL,hR,hLip,hInverse,hbox,hrev⟩ :=
    plateGenuine_reverse_start_collar hU hG hp x₀ S T hS hT hS0 hT0 Exp Log Ray hExp hLog hRay hr hl hzero hscale hF
  refine ⟨δ,hδ,?_⟩
  intro C D coord X Y hX hY hcX hcY hsep hXs hYs hCX hDY ξ η iξ iη hξ hη hξX hηY k hk s Lξ Lη hs hsdim hgap hLξ hLη hFξ hFη hdiff hdiff' rel hrel rectBudget hrect
  have hXY : X×ˢY⊆T := fun p pp=>hbox ⟨hXs pp.1,hYs pp.2⟩
  have hYX : Y×ˢX⊆T := fun p pp=>hbox ⟨hYs pp.1,hXs pp.2⟩
  have hn : ∀ p∈(X×ˢY)∪(Y×ˢX),Log p≠0 := by
    intro p pp
    rcases pp with pp|pp
    · exact (hInverse p.1 (hXs pp.1) p.2 (hYs pp.2)
        (fun he=>Set.disjoint_left.mp hsep pp.1 (he ▸ pp.2))).1
    · exact (hInverse p.1 (hYs pp.1) p.2 (hXs pp.2)
        (fun he=>Set.disjoint_left.mp hsep pp.2 (he ▸ pp.1))).1
  obtain ⟨δsep,hδsep,hsepXY,hsepYX⟩ := plateGenuine_box_log_lower Log T hLog.continuousOn X Y hX hY hXY hYX hn
  obtain ⟨α,b,hα,hα1,hb,hgap'⟩ := plateGenuine_choose_exponents (Module.finrank ℝ E:ℝ) s k (by positivity) hgap
  let omegaVal := min (1/2:ℝ) (rectBudget/(2*((d:ℝ)+1)))
  have homegaVal : 0<omegaVal := lt_min (by norm_num) (div_pos hrect (by positivity))
  have homegaVal1 : omegaVal≤1 := (min_le_left _ _).trans (by norm_num)
  have homegaVald : (d:ℝ)*omegaVal<rectBudget := by
    have h := (le_div_iff₀ (by positivity : 0<2*((d:ℝ)+1))).mp (min_le_right (1/2:ℝ) (rectBudget/(2*((d:ℝ)+1))))
    have he : (d:ℝ)*omegaVal*2≤rectBudget := by
      calc
        _ ≤ omegaVal*(2*((d:ℝ)+1)) := by nlinarith [homegaVal.le]
        _ ≤ _ := h
    linarith
  obtain ⟨Fam⟩ := plateActualDiffuse_ambient_family C D coord Exp Log S T (X×ˢY) (Y×ˢX)
    hS hT hExp hLog hr hl (hX.prod hY) (hcX.prod hcY) hXY (hY.prod hX) (hcY.prod hcX) hYX
    X Y hX hY hcX hcY hCX hDY Subset.rfl Subset.rfl δsep hδsep
    (fun p pp=>hrev p ⟨hXs pp.1,hYs pp.2⟩) (fun p pp=>hrev p ⟨hYs pp.1,hXs pp.2⟩)
    hsepXY hsepYX ξ η hξ hη hξX hηY k hk s s Lξ Lη hLξ hLη hsdim hsdim hFξ hFη hdiff hdiff'
    hα hα1 hb homegaVal homegaVal1 hgap' hgap' rel hrel
  refine ⟨omegaVal,b,homegaVal,homegaVal1,hb,homegaVald,Fam,?_,?_⟩
  · intro N
    obtain ⟨I,hI,A,B,hAB,he⟩ := Fam.rectangles N
    refine ⟨I,hI.trans ?_,A,B,hAB,he⟩
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right homegaVald.le (Nat.cast_nonneg (α:=ℝ) N)]
  let K := max Lξ Lη
  have hK : 0≤K := hLξ.trans (le_max_left _ _)
  refine ⟨3*K*(3*(L:ℝ)*(R:ℝ))^s,by positivity,?_⟩
  intro N p r hrp hr1
  have hΓ : Fam.ΓN N⊆X×ˢY := Fam.subset_box C D coord ξ η Log rel k omegaVal b X Y hCX hDY N
  apply radialLog_original_pin_start ξ η Exp Log (Fam.ΓN N) L R hL hR _ _ hK _ _ p r hrp hr1
  · intro x hx
    rcases hx with ⟨y,hy⟩|⟨y,hy⟩
    · exact hLip x (hXs (hΓ hy).1)
    · exact hLip x (hYs (hΓ hy).2)
  · intro z hz
    have hpz := hΓ hz
    have hne : z.1≠z.2 := fun he=>Set.disjoint_left.mp hsep hpz.1 (he ▸ hpz.2)
    exact ⟨hInverse z.1 (hXs hpz.1) z.2 (hYs hpz.2) hne,
      hInverse z.2 (hYs hpz.2) z.1 (hXs hpz.1) hne.symm⟩
  · intro y u hu
    exact (hFξ y u hu.le).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro y u hu
    exact (hFη y u hu.le).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
end
end FrostmanCube
end Falconer
