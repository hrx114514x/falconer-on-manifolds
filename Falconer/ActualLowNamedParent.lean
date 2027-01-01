import Falconer.ActualLowNamedShell
open Set MeasureTheory Metric Filter
open scoped ENNReal Interval BigOperators
namespace Falconer
noncomputable section
open TranslatedBinCollision
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actual_low_plateau_collision {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (G : Set X) (hG : MeasurableSet G)
    (w : X→ℝ≥0∞) [IsFiniteMeasure (μ.withDensity w)]
    (c : ℝ≥0∞) (hc : c<⊤) (hw : ∀ x∈G,c≤w x)
    (T : Set (X×X)) (hT : MeasurableSet T) :
    c^2*((μ.restrict G).prod (μ.restrict G)) T ≤
      ((μ.withDensity w).prod (μ.withDensity w)) T := by
  let m := μ.restrict G
  have hm : c • m ≤ μ.withDensity w := by
    change c • μ.restrict G ≤ _
    rw [←withDensity_const,←withDensity_indicator hG]
    exact withDensity_mono (Eventually.of_forall fun x=> by
      by_cases hx:x∈G
      · rw [indicator_of_mem hx]; exact hw x hx
      · simp [hx])
  rw [←low_scaled_product_apply m c hc T hT]
  exact finite_measure_prod_monotone hm hm T
/-- The tested positive parent D_i is dominated by the actual full-list
weighted original Fourier energy over the low band. For the fixed
collision tolerance Ctest we choose the smaller initial bandwidth
2^t/Ctest; enlarging back to 2^t uses only positivity. -/
theorem actual_low_named_parent {d N : ℕ} [Nontrivial E]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (ρ : Measure E) [IsFiniteMeasure ρ]
    (A : ℕ→ℝ) (q a t i n : ℕ) (hat : a≤t)
    (M : ℝ) (hM : 0 < M) (D : E×E→ℝ) (hD : Measurable D)
    (dmin dmax : ℝ) (hdmin : 0 < dmin) (hdmax : 0 < dmax)
    (F : FullAnchorTests (SuffixAnchorIndex d) E) (pole : DirectionSphere E)
    (w : SuffixParent b o C₀ P×SuffixParent b o C₀ Q→DirectionSphere E)
    (hsep : ∀ xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q,
      dmin≤(2:ℝ)^a*D (xy.1,xy.2) ∧ (2:ℝ)^a*D (xy.1,xy.2)≤dmax)
    (hG : MeasurableSet (actualSuffixTestRelation A q a t i F
      (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w))
    (Ctest : ℝ) (hCtest : 2*Real.pi≤Ctest) :
    let μ := ρ.comap ((↑):SuffixParent b o C₀ P→E)
    let ν := ρ.comap ((↑):SuffixParent b o C₀ Q→E)
    let D' := fun xy : SuffixParent b o C₀ P×SuffixParent b o C₀ Q=>D (xy.1,xy.2)
    let m := (μ.prod ν).withDensity
      (actualLowOriginalDensity A q a t i n M D' F pole
        (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w)
    suffixNamedD (N:=N) A q a t i b o C₀ P Q F w D ρ Ctest M ≤
      (2*Ctest/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2))*((2:ℝ)^a)⁻¹*
        (∫ r in (0:ℝ)..((2:ℝ)^t),lowDistanceEnergy m D' r) := by
  dsimp only
  let X := SuffixParent b o C₀ P
  let Y := SuffixParent b o C₀ Q
  let μ := ρ.comap ((↑):X→E)
  let ν := ρ.comap ((↑):Y→E)
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  haveI : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [comap_subtype_coe_apply (suffixPhysicalCube_measurable b o _)]; exact measure_lt_top _ _⟩
  let D' := fun xy : X×Y => D (xy.1,xy.2)
  have hD' : Measurable D' := hD.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  let G := actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w
  let wgt := actualLowOriginalDensity A q a t i n M D' F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w
  let m := (μ.prod ν).withDensity wgt
  let law := ((μ.prod ν).restrict G).map D'
  let qD := dmax^(-(n:ℝ)/2)
  let lo := qD/M^2
  have hqD : 0 < qD := Real.rpow_pos_of_pos hdmax _
  have hlo : 0 < lo := by dsimp [lo]; positivity
  let W := ENNReal.ofReal (dmin^(-(n:ℝ)/2)/M^2)
  have hm : m≤W • (μ.prod ν) := by
    change (μ.prod ν).withDensity wgt≤_
    rw [←withDensity_const]
    apply withDensity_mono
    apply Eventually.of_forall
    intro p
    have hu := actualLowOriginalDensity_nested_bound A q a t t i n (le_refl t) M hM D' dmin hdmin
      (fun p=> (hsep p).1) F pole (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w p
    refine hu.trans ?_
    by_cases hp:p∈actualSuffixTestRelation A q a t (i+1) F (suffixParentLeaf b o C₀ P N) (suffixParentLeaf b o C₀ Q N) w
    · rw [indicator_of_mem hp]
    · simp [hp]
  haveI : IsFiniteMeasure (W • (μ.prod ν)) := ⟨by
    rw [Measure.smul_apply]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  haveI : IsFiniteMeasure m := isFiniteMeasure_of_le _ hm
  have hloW : ∀ p∈G, ENNReal.ofReal lo≤wgt p :=
    actualLowOriginalDensity_plateau_bound A q a t i n M hM D' dmax hdmax
      (fun p=>⟨hdmin.trans_le (hsep p).1,(hsep p).2⟩) F pole _ _ w
  let δ := Ctest*(2:ℝ)^(-(t:ℝ))
  let B := (2:ℝ)^t/Ctest
  have hCt : 0 < Ctest := (by positivity : 0<2*Real.pi).trans_le hCtest
  have hCt1 : 1≤Ctest := (by linarith [Real.pi_gt_three] : 1≤2*Real.pi).trans hCtest
  have hB : 0 < B := by dsimp [B]; positivity
  have hBbig : B≤(2:ℝ)^t := div_le_self (by positivity) hCt1
  have hBδ : B*δ≤Real.pi := by
    dsimp [B,δ]
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    have he : (2:ℝ)^t/Ctest*(Ctest*((2:ℝ)^t)⁻¹)=1 := by field_simp
    rw [he]
    linarith [Real.pi_gt_three]
  let T := {p : (X×Y)×(X×Y) | |D' p.1-D' p.2|≤δ}
  have hT : MeasurableSet T := measurableSet_le
    (continuous_abs.measurable.comp ((hD'.comp measurable_fst).sub (hD'.comp measurable_snd))) measurable_const
  have hh := actual_low_plateau_collision (μ.prod ν) G hG wgt (ENNReal.ofReal lo) ENNReal.ofReal_lt_top hloW T hT
  have hmaj := lowDistance_collision_energy m D' hD' hB hBδ
  have hmap : (((μ.prod ν).restrict G).prod ((μ.prod ν).restrict G)) T =
      (law.prod law) (collision ((2:ℝ)^(-(t:ℝ))) Ctest 0) := by
    have he : T=Prod.map D' D' ⁻¹' collision ((2:ℝ)^(-(t:ℝ))) Ctest 0 := by
      ext p
      simp [T,δ,collision,Prod.map_apply]
    rw [he]
    have hmap' := Measure.map_prod_map ((μ.prod ν).restrict G) ((μ.prod ν).restrict G) hD' hD'
    change _ = ((Measure.map D' ((μ.prod ν).restrict G)).prod (Measure.map D' ((μ.prod ν).restrict G))) _
    rw [hmap']
    exact (Measure.map_apply (hD'.prodMap hD') (measurableSet_collision _ _ _)).symm
  rw [hmap] at hh
  have hb : ENNReal.ofReal ((2/Real.pi)^2)*(ENNReal.ofReal lo)^2*
      ((law.prod law) (collision ((2:ℝ)^(-(t:ℝ))) Ctest 0)) ≤
      ENNReal.ofReal ((2/B)*∫ r in (0:ℝ)..B,lowDistanceEnergy m D' r) := by
    rw [mul_assoc]
    exact (mul_le_mul_left' hh _).trans hmaj
  have hnn : 0≤(∫ r in (0:ℝ)..B,lowDistanceEnergy m D' r) :=
    intervalIntegral.integral_nonneg hB.le (fun r _=>lowDistanceEnergy_nonneg m D' r)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0≤(2/Real.pi)^2),ENNReal.toReal_ofReal hlo.le,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hnn)] at hreal
  have hmon : (∫ r in (0:ℝ)..B,lowDistanceEnergy m D' r)≤∫ r in (0:ℝ)..((2:ℝ)^t),lowDistanceEnergy m D' r :=
    intervalIntegral.integral_mono_interval le_rfl hB.le hBbig
      (Eventually.of_forall (lowDistanceEnergy_nonneg m D'))
      ((continuous_lowDistanceEnergy m D' hD').intervalIntegrable _ _)
  have hh1 := hreal.trans (mul_le_mul_of_nonneg_left hmon (by positivity : 0≤2/B))
  have hpos : 0 < (2/Real.pi)^2*qD^2 := by positivity
  change suffixNamedD (N:=N) A q a t i b o C₀ P Q F w D ρ Ctest M ≤ _
  unfold suffixNamedD
  dsimp only
  change (2:ℝ)^(t-a)*(M^4)⁻¹*((law.prod law) (collision ((2:ℝ)^(-(t:ℝ))) Ctest 0)).toReal ≤
    (2*Ctest/((2/Real.pi)^2*qD^2))*((2:ℝ)^a)⁻¹*(∫ r in (0:ℝ)..((2:ℝ)^t),lowDistanceEnergy m D' r)
  have hpow : (2:ℝ)^t=(2:ℝ)^a*(2:ℝ)^(t-a) := by rw [←pow_add,Nat.add_sub_of_le hat]
  let K := (2:ℝ)^(t-a)/((2/Real.pi)^2*qD^2)
  have hK : 0≤K := by dsimp [K]; positivity
  calc
    _ = K*((2/Real.pi)^2*lo^2*((law.prod law) (collision ((2:ℝ)^(-(t:ℝ))) Ctest 0)).toReal) := by
      dsimp [K,lo]
      field_simp [hM.ne',hqD.ne',Real.pi_ne_zero]
      <;> ring
    _ ≤ K*((2/B)*∫ r in (0:ℝ)..((2:ℝ)^t),lowDistanceEnergy m D' r) := mul_le_mul_of_nonneg_left hh1 hK
    _ = _ := by
      dsimp [K,B]
      rw [hpow]
      field_simp [hCt.ne',hqD.ne',Real.pi_ne_zero]
      <;> ring
end
end Falconer
