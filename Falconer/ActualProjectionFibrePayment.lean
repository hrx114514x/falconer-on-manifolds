import Falconer.ActualProjectionMarkovPayment
import Falconer.ActualOriginalDirectionFibre
import Falconer.RenUniformSubpower

open Set MeasureTheory Filter Metric
open scoped ENNReal
namespace Falconer
noncomputable section

/-- Real numerical Markov budget applied directly to the original
subprobability angular law. The original ENNReal bad set mass is
converted back with no probability reconditioning. -/
theorem projection_bad_ENNReal_numeric {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (G : Set Ω) (Cstar : ℝ≥0∞) (hCstar : Cstar<⊤)
    {R σ k loss H a₀ W₀ K₀ L₀ S : ℝ}
    (hR : 1≤R) (hσ : 0≤σ) (hk : 0≤k) (hloss : 0≤loss)
    (hH : 0<H) (ha₀ : 0<a₀) (hW₀ : 0≤W₀) (hK₀ : 0≤K₀) (hL₀ : 0≤L₀)
    {a W K L : ℝ} (n : ℕ) (ha : a₀≤a) (hW : 0≤W) (hK : 0≤K) (hL : 0≤L)
    (hν : ν univ≤1)
    (hWb : W≤W₀*H⁻¹*R^(500*σ)) (hKb : K≤K₀*R^(k+loss))
    (hLb : L≤L₀*R^σ) (hnb : (n:ℝ)≤R^σ)
    (Q : ℝ) (hQ : ((2+2*W₀/a₀)*(1+Cstar.toReal*K₀*L₀*2^S))/((2/Real.pi)^2)
        *R^(k+loss+503*σ)≤Q)
    (hmarkov : ENNReal.ofReal ((2/Real.pi)^2)*ENNReal.ofReal (Q*H⁻¹)*ν Gᶜ≤
      ENNReal.ofReal (2/H+2*W/a)*(ν univ+(n:ℝ≥0∞)*(Cstar*ENNReal.ofReal (K*(L*2^S))))) :
    ν Gᶜ≤ENNReal.ofReal (R^(-σ)) := by
  let C := Cstar.toReal
  let Q₀ := ((2+2*W₀/a₀)*(1+C*K₀*L₀*2^S))/((2/Real.pi)^2)*R^(k+loss+503*σ)
  have hQ₀ : 0≤Q₀ := by dsimp [Q₀,C]; positivity
  have hQpos : 0≤Q := hQ₀.trans hQ
  have ha' : 0<a := ha₀.trans_le ha
  have hrightfinite : ENNReal.ofReal (2/H+2*W/a)*(ν univ+(n:ℝ≥0∞)*(Cstar*ENNReal.ofReal (K*(L*2^S))))≠⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨measure_lt_top _ _,ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        (ENNReal.mul_lt_top hCstar ENNReal.ofReal_lt_top)⟩)).ne
  have hreal := ENNReal.toReal_mono hrightfinite hmarkov
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤(2/Real.pi)^2),
    ENNReal.toReal_ofReal (by positivity : 0≤Q*H⁻¹),
    ENNReal.toReal_ofReal (by positivity : 0≤2/H+2*W/a),
    ENNReal.toReal_natCast,ENNReal.toReal_add (measure_ne_top ν _) (ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hCstar.ne ENNReal.ofReal_ne_top)),
    ENNReal.toReal_ofReal (by positivity : 0≤K*(L*2^S))] at hreal
  have hmass : (ν univ).toReal≤1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hν
  have hbad := actual_projection_markov_numeric hR hσ hk hloss hH ha₀ hW₀ hK₀ hL₀
    (show 0≤C from ENNReal.toReal_nonneg) ha hW hK hL (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    hWb hKb hLb hnb (by
      dsimp only
      change (2/Real.pi)^2*(Q₀*H⁻¹)*(ν Gᶜ).toReal≤_
      calc
        _ ≤ (2/Real.pi)^2*(Q*H⁻¹)*(ν Gᶜ).toReal := by gcongr
        _ ≤ (2/H+2*W/a)*((ν univ).toReal+(n:ℝ)*(C*(K*(L*2^S)))) := hreal
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have he : (n:ℝ)*(C*(K*(L*2^S)))=(n:ℝ)*C*K*(L*2^S) := by ring
          rw [he]
          linarith)
  rw [←ENNReal.ofReal_toReal (measure_ne_top ν _)]
  exact ENNReal.ofReal_le_ofReal hbad

section Actual
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- The actual projection test used by the original physical masks
has power-small bad mass on the actual sphere fibre. The normalized
anchor Frostman bound, phase covector and cap estimates are explicit;
the physical bandwidth/threshold and Markov payment are assembled. -/
theorem originalProjection_actual_fibre_bad_power {S : ℝ} (hS : 0≤S)
    (hd : (Module.finrank ℝ E:ℝ)≤2*S) :
    ∃ Cstar : ℝ≥0∞, Cstar<⊤ ∧
    ∀ (Φ : E×E→ℝ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (ρ : Measure E) [IsFiniteMeasure ρ] (R σ J c : ℝ)
    (hR : 1≤R) (hσ : 0≤σ) (hJ : 0<J) (hc : 0<c) (Q : ℕ→ℕ→ℝ)
    (hodd : ∀ j (w : DirectionSphere E), suffixProjectionCovector Φ b o C j (-w)=
      -suffixProjectionCovector Φ b o C j w)
    (hgap : ∀ n j (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c j →
      ∀ xy∈suffixProjectionDomain b o C j,
      ‖suffixProjectionCovector Φ b o C j v (xy.1-xy.2)-
        suffixProjectionCovector Φ b o C j w (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j)
    (j : SuffixAnchorIndex d) (hj : j.2.length=j.1.1)
    (hQ : 0≤Q j.1.1 (j.1.1+j.1.2.1)),
    let Y := suffixPhysicalCube b o (C.descend j.2)
    let τ := originalProjectionNormalizedLaw ρ Y
      (suffixPhysicalCentre b o (C.descend j.2)) (C.descend j.2).side
    let H := (2:ℝ)^j.1.2.1
    let W := suffixProjectionWidth R σ J 0 j/(C.descend j.2).side
    (hpos : ρ Y≠0) →
    Continuous (suffixProjectionCovector Φ b o C j) →
    ∀ {a : ℝ}, 0<a →
    (∀ w, a≤‖(InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j w)‖) →
    (∀ w u : DirectionSphere E, dist w u≤2*dist
      (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j w)))
      (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j u)))) →
    ∀ (ν : Measure (DirectionSphere E)) [IsFiniteMeasure ν] {K L rmin : ℝ},
    1≤K → 1≤L → 0≤rmin → ν univ≤1 → rmin*H≤4 →
    (∀ x : E, ∀ r : ℝ, H⁻¹≤r → r≤1 → τ (closedBall x r)≤ENNReal.ofReal (K*r^S)) →
    (∀ w r, rmin≤r → r≤1 → ν (closedBall w r)≤ENNReal.ofReal (L*r^S)) →
    ∀ {k loss a₀ W₀ K₀ L₀ : ℝ},0≤k→0≤loss→0<a₀→0≤W₀→0≤K₀→0≤L₀→a₀≤a→
      W≤W₀*H⁻¹*R^(500*σ)→K≤K₀*R^(k+loss)→L≤L₀*R^σ→
      (j.1.2.1:ℝ)≤R^σ→
      ((2+2*W₀/a₀)*(1+Cstar.toReal*K₀*L₀*2^S))/((2/Real.pi)^2)
        *R^(k+loss+503*σ)≤Q j.1.1 (j.1.1+j.1.2.1)→
    ν (((suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap).good 0 j)ᶜ)≤ENNReal.ofReal (R^(-σ)) := by
  obtain ⟨Cstar,hCstar,HM⟩ := suffixOriginalProjection_bad_Markov (E:=E) (d:=d) hS hd
  refine ⟨Cstar,hCstar,?_⟩
  intro Φ b o C ρ iρ R σ J c hR hσ hJ hc Q hodd hgap j hj hQ
  dsimp only
  intro hpos hcont a ha hmag hInv ν iν K L rmin hK hL hrmin hν hmin hsp hcap
  intro k loss a₀ W₀ K₀ L₀ hk hloss ha₀ hW₀ hK₀ hL₀ ha' hWb hKb hLb hn hbudget
  have H := HM Φ b o C ρ R σ J c (zero_lt_one.trans_le hR) hJ hc Q hodd hgap j hj hQ
    hpos hcont ha hmag hInv ν hK hL hrmin hν hmin hsp hcap
  let W := suffixProjectionWidth R σ J 0 j/(C.descend j.2).side
  have hW : 0≤W := by
    dsimp [W,suffixProjectionWidth,directionTestWidth]
    simp only [Nat.cast_zero,zero_div,sub_zero]
    exact div_nonneg (by positivity) (C.descend j.2).pos.le
  exact projection_bad_ENNReal_numeric ν _ Cstar hCstar hR hσ hk hloss
    (by positivity : 0<(2:ℝ)^j.1.2.1) ha₀ hW₀ hK₀ hL₀ j.1.2.1 ha' hW
    (zero_le_one.trans hK) (zero_le_one.trans hL) hν hWb hKb hLb hn _ hbudget H

/-- Pay the exact physical original anchor width by its literal dyadic
side length. This makes W₀ a single fixed positive root constant. -/
theorem original_projection_width_at_root {R σ J : ℝ} (hR : 0<R)
    (C : FrostmanCube d) (j : SuffixAnchorIndex d) (hj : j.2.length=j.1.1) :
    suffixProjectionWidth R σ J 0 j/(C.descend j.2).side=
      (2/C.side)*((2:ℝ)^j.1.2.1)⁻¹*R^(500*σ) := by
  unfold suffixProjectionWidth directionTestWidth
  simp only [Nat.cast_zero,zero_div,sub_zero]
  rw [C.descend_side,hj,Nat.cast_add,Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_natCast,mul_inv_rev]
  field_simp [C.pos.ne']
  <;> ring
end Actual

end
end Falconer
