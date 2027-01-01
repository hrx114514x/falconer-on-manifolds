import Falconer.IntrinsicChargedLocalShellShifted
import Falconer.RenUniformSubpower
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Falconer
noncomputable section
theorem actual_normalized_original_pin_cap_eventual {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A B : Set E) (hA : 0<μ A) (hB : 0<ν B)
    (w : E→E→E) (G : ℕ→Set (E×E)) {S σ σ' : ℝ} (hgap : σ<σ')
    (hG : ∀ N,radialCapEstimate (radialOriginalPinTest μ ν w (fun y x=>w x y)) (G N) S σ N) :
    ∃ N₀,∀ N≥N₀,radialCapEstimate
      (radialOriginalPinTest ((μ A)⁻¹•μ.restrict A) ((ν B)⁻¹•ν.restrict B) w (fun y x=>w x y))
      (G N∩(A×ˢB)) S σ' N := by
  let c := max ((μ A)⁻¹).toReal ((ν B)⁻¹).toReal
  have hc : 0≤c := le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  have ha : (μ A)⁻¹≠⊤ := ENNReal.inv_ne_top.mpr hA.ne'
  have hb : (ν B)⁻¹≠⊤ := ENNReal.inv_ne_top.mpr hB.ne'
  have hbase : 1 < (2:ℝ)^(σ'-σ) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hgap)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hbase).eventually_ge_atTop c)
  refine ⟨N₀,?_⟩
  intro N hN p r hr hr1
  have hpow : c≤(2:ℝ)^((σ'-σ)*N) := by
    rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
    exact hN₀ N hN
  have hmul : ENNReal.ofReal c * ENNReal.ofReal ((2:ℝ)^(σ*N)*r^S)≤
      ENNReal.ofReal ((2:ℝ)^(σ'*N)*r^S) := by
    rw [←ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (2:ℝ)^((σ'-σ)*N)*(2^(σ*N)*r^S) := mul_le_mul_of_nonneg_right hpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg ((radialDepthRadius_pos N).le.trans hr) _))
      _ = _ := by
        rw [←mul_assoc,←Real.rpow_add (by norm_num)]
        congr 2
        ring
  have hpin : radialOriginalPinTest ((μ A)⁻¹•μ.restrict A) ((ν B)⁻¹•ν.restrict B)
      w (fun y x=>w x y) (G N∩(A×ˢB)) p r ≤
      ENNReal.ofReal c*radialOriginalPinTest μ ν w (fun y x=>w x y) (G N) p r := by
    cases p with
    | inl p =>
      obtain ⟨x,v⟩ := p
      simp only [radialOriginalPinTest,Measure.smul_apply,smul_eq_mul]
      rw [←ENNReal.ofReal_toReal hb]
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      exact ((Measure.restrict_le_self (μ:=ν)) _).trans (measure_mono (fun y hy=>⟨hy.1.1,hy.2⟩))
    | inr p =>
      obtain ⟨y,v⟩ := p
      simp only [radialOriginalPinTest,Measure.smul_apply,smul_eq_mul]
      rw [←ENNReal.ofReal_toReal ha]
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      exact ((Measure.restrict_le_self (μ:=μ)) _).trans (measure_mono (fun x hx=>⟨hx.1.1,hx.2⟩))
  exact hpin.trans ((mul_le_mul_left' (hG N p r hr hr1) _).trans hmul)

theorem actual_restrict_map_tv_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m:Measure X) [IsFiniteMeasure m] (F:X→Y) (hF:Measurable F)
    (G:Set X) (hG:MeasurableSet G) :
    ((m.map F).toSignedMeasure-((m.restrict G).map F).toSignedMeasure).totalVariation univ=m Gᶜ := by
  letI : IsFiniteMeasure (m.withDensity (fun _=>1)) := by
    change IsFiniteMeasure (m.withDensity (1:X→ℝ≥0∞))
    rw [withDensity_one]
    infer_instance
  have h := smoothPatch_weighted_pushforward_tv m F hF (fun _=>1) 1 (by simp)
    (Eventually.of_forall fun _=>le_rfl) univ G hG (subset_univ _)
  have heq : (univ:Set X)\G=Gᶜ := by ext x; simp
  simpa [withDensity_one,Measure.restrict_univ,heq] using h.1
end
end Falconer
