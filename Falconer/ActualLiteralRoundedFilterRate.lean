import Falconer.ActualOuterFilterRate
import Falconer.ActualLiteralNamedPolyAbsorb
import Falconer.ActualLiteralTwoOuterClassesCut
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The regular trimming exponent lam is fixed before rounding the
actual angular slack σ_N. Since lam≤σ₀≤σ_N, both class/cardinality
and actual rounded bad-fibre charges fit in one strictly positive
power. This is exactly the hRate inequality of the shifted outer
physical masked-shell constructor, without an extra rate premise. -/
theorem actualLiteral_outer_rounded_filter_rate
    {d:ℕ} (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s err lam κ σ₀:ℝ) (hlam:0<lam) (hlamσ:lam≤σ₀) (σ:ℕ→ℝ)
    (P Q:∀ N:ℕ,ActualLiteralOuterClasses E d N)
    (ΓN Gs:ℕ→Set (E×E)) (K:ℝ≥0∞) (hK:K<⊤) (c:ℝ) (hc:0<c)
    (N₁:ℕ)
    (hP:∀ N≥N₁,(P N).Good b o C μ s err lam κ)
    (hQ:∀ N≥N₁,(Q N).Good b o C ν s err lam κ)
    (hσ:∀ N≥N₁,σ₀≤σ N)
    (hgeom:∀ N≥N₁,(μ.prod ν) (ΓN N\Gs N)≤K*ENNReal.ofReal (((2:ℝ)^N)^(-c))) :
    ∃ Ac≥(0:ℝ),∃ e:ℝ,0<e ∧ ∃ N₀≥N₁,∀ n≥N₀,
      let k := n+1
      let R := (2:ℝ)^k
      let η := ENNReal.ofReal (R^(-σ k))
      (μ.prod ν) (ΓN k\Gs k)+
      (μ (⋃ i∈(P k).ids,(P k).X i)ᶜ+ν (⋃ j∈(Q k).ids,(Q k).X j)ᶜ+
       ((Q k).ids.card:ℝ≥0∞)*((k+1)*((k+1)*2)+1:ℕ)*η+
       ((P k).ids.card:ℝ≥0∞)*((k+1)*((k+1)*2)+1:ℕ)*η)
      ≤ENNReal.ofReal (Ac*R^(-e)) := by
  obtain ⟨N₂,hN₂⟩ := actualLiteral_dyadic_poly_absorb (C:=3) (by norm_num : 0≤(3:ℝ)) (show 0<lam/4 by positivity) 2
  let Ac := K.toReal+5
  let e := min c (lam/2)
  refine ⟨Ac,by positivity,e,lt_min hc (half_pos hlam),max N₁ N₂,le_max_left _ _,?_⟩
  intro n hn
  let k:=n+1
  let R := (2:ℝ)^k
  let η := ENNReal.ofReal (R^(-σ k))
  have hk₁ : N₁≤k := by dsimp [k]; omega
  have hk₂ : N₂≤k := by dsimp [k]; omega
  have hR : 1≤R := by dsimp [R]; exact one_le_pow₀ (by norm_num)
  have hdesc : (((k+1)*((k+1)*2)+1:ℕ):ℝ)≤R^(lam/4) := by
    refine le_trans ?_ (hN₂ k hk₂)
    push_cast
    have hk : 0≤(k:ℝ) := Nat.cast_nonneg _
    nlinarith
  have hσk : lam≤σ k := hlamσ.trans (hσ k hk₁)
  have hη : η≤ENNReal.ofReal (R^(-lam)) := ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hσk))
  have hp := hP k hk₁
  have hq := hQ k hk₁
  dsimp [ActualLiteralOuterClasses.Good] at hp hq
  have H := actual_outer_filter_rate hR hc hlam K hK
    ((μ.prod ν) (ΓN k\Gs k))
    (μ (⋃ i∈(P k).ids,(P k).X i)ᶜ) (ν (⋃ j∈(Q k).ids,(Q k).X j)ᶜ)
    η η (P k).ids.card (Q k).ids.card ((k+1)*((k+1)*2)+1)
    (hgeom k hk₁) hp.2.1 hq.2.1 hη hη hp.1 hq.1 hdesc
  simpa only [Ac,e,add_assoc] using H
end
end Falconer
