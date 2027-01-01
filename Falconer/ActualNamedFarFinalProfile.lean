import Falconer.ActualNamedFarFinalOriginal
import Falconer.ActualNamedFarBands
import Falconer.ActualNamedFarProfile

open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- The actual named far term from shellNamedH_physical_near_actual,
with physical dyadic frequency ratio and original parent mass,
is paid by its finite true internal-distance bands. Each X j is the
raw retained stationary integral estimated by actualNamedFar_retained_band_bound;
Err j is the actual retained stationary/unbalanced error.
The normalized result uses the same D-state maxima, no independent
unnamed collision input. -/
theorem shellNamedFar_profile_bound {S : Set E} (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (ρ : Measure E) [IsFiniteMeasure ρ]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (e m Ma R₀ v a : ℝ) (hm : 0 < m) (hMa : 0 < Ma) (hR₀ : 1≤R₀)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(e,(w,x))∈U)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X,Φ₁ (w,x)=e*Ψ (e,(w,F x)))
    (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y,Φ₂ (w,y)=e*Ψ (e,(w,G y)))
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) {h : ℝ} (hh : 0<h) (k : ℕ)
    (s₁ s₂ : Finset (Fin d→ℤ))
    (lo hi : ℕ) (hlohi : lo≤hi)
    (hlower : (2:ℝ)^(-((hi+1:ℕ):ℝ))≤((k:ℝ)-2*d)*h)
    (hupper : ∀ p∈actualNamedFarFineUnion b o₁ o₂ h k X Y s₁ s₂,
      actualFarInternalMax p≤(2:ℝ)^(-(lo:ℝ)))
    (depth I AA loss esc K Mb : ℕ→ℝ) (Lead Err Z : ℕ→ℝ≥0∞)
    (hband : ∀ j∈Finset.Icc lo hi,
      (∫⁻ p in ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j,
        ‖shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ (R₀^v)
          (volume : Measure E).toSphere (volume : Measure E).toSphere p‖ₑ
        ∂(ρ.prod ρ).prod (ρ.prod ρ))≤Lead j+Err j)
    (hK : ∀ j∈Finset.Icc lo hi,0≤K j) (hMb : ∀ j∈Finset.Icc lo hi,0≤Mb j)
    (hAA : ∀ j∈Finset.Icc lo hi,AA j=I j-(d:ℝ)*(depth j-a)/2)
    (hmass : ∀ j∈Finset.Icc lo hi,Mb j/Ma≤R₀^(-I j+esc j))
    (hLead : ∀ j∈Finset.Icc lo hi,Lead j ≤ ENNReal.ofReal
      (K j*R₀^(2*I j+loss j)*R₀^(-((d:ℝ)-1)*(v-depth j))*(Mb j)^4*R₀^(-(v-depth j)))*Z j) :
    let R := R₀^v
    let P := R₀^a
    let α := (volume : Measure E).toSphere
    let C := fun (i : NearShellGridPair d) z => actualGraphChild Ψ e R
      (shellGraphCellMeasure S F ρ (nearShellCell b o₁ h X i.1))
      (shellGraphCellMeasure S G ρ (nearShellCell b o₂ h Y i.2))
      (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) z/(m:ℂ)
    ENNReal.ofReal ((R/P)^d*(m/(Ma*Ma))^2*‖∫ z,farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>C i z)
      ∂actualGraphParameterMeasure (α.prod α)‖) ≤
      (∑ j∈Finset.Icc lo hi, ENNReal.ofReal (K j*R₀^(-2*AA j+loss j+4*esc j))*Z j)+
        ENNReal.ofReal (R₀^((d:ℝ)*(v-a))/Ma^4)*(∑ j∈Finset.Icc lo hi,Err j) := by
  dsimp only
  have hR0 : 0<R₀ := zero_lt_one.trans_le hR₀
  have H := shellNamedFar_original_bound hS F G ρ ρ X Y hX hY hXS hYS hU hΨ e (R₀^v) (R₀^a) m Ma Ma hm
    (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hR0 _) hMa hMa hdom
    Φ₁ Φ₂ b₁ b₂ hb₁ hb₂ hB₁ hB₂ hP₁ hP₂ b o₁ o₂ hh k s₁ s₂
  rw [actualNamedFar_profile_normalizer hR0 d v a Ma] at H
  refine H.trans (actualNamedFar_profile_sum ((ρ.prod ρ).prod (ρ.prod ρ))
    (actualNamedFarFineUnion b o₁ o₂ h k X Y s₁ s₂) ((X×ˢX)×ˢ(Y×ˢY))
    ((hX.prod hX).prod (hY.prod hY)) ?_ (Finset.Icc lo hi) ?_ _ hR₀ hMa
      depth I AA loss esc K Mb Lead Err Z hband hK hMb hAA hmass hLead)
  · intro p hp
    obtain ⟨z,hz,hp⟩ := mem_iUnion₂.mp hp
    exact ⟨⟨hp.1.1.1,hp.1.2.1⟩,⟨hp.2.1.1,hp.2.2.1⟩⟩
  · intro p hp
    exact actualFarDyadicBand_cover lo hi hlohi p
      (hlower.trans_lt (actualNamedFarFineUnion_lower b o₁ o₂ hh k X Y s₁ s₂ p hp)) (hupper p hp)

end
end Falconer
