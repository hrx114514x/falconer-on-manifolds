import Falconer.ActualLiteralNamedFarShellSelect

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- Join the actual retained stationary bound (with its selected
true positive child) and the original discarded/unbalanced integral
into the full original band. No extra energy or measure is chosen. -/
theorem actualLiteralFarBandOutput_of_retained
    (ctx : ActualLiteralNamedContext E d N) (mProf : ℕ→ℝ)
    (a₀ t₀ a b v i j : ℕ) (P Q : List (Fin d→Bool))
    (u₁ u₂ : ActualLiteralLiftedEndpoint E V) (loss : ℝ)
    (W : Set ((E×E)×(E×E))) (L E₁ E₂ : ℝ≥0∞)
    (hL : L≤actualLiteralFarBandLead ctx mProf a b v loss) :
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let B := ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j
    let f := fun z=>‖shellOriginalInternalKernel ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i)
      (u₂.symbol ctx a₀ t₀ a i) ((2:ℝ)^v) (volume : Measure E).toSphere (volume : Measure E).toSphere z‖ₑ
    let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
    ∀ (hW : W⊆B)
      (hret : ∃ P' Q' : List (Fin d→Bool), P'.length=b ∧ Q'.length=b ∧
        ((P'.take a=P ∧ Q'.take a=P) ∨ (P'.take a=Q ∧ Q'.take a=Q)) ∧
        (∫⁻ z in W,f z ∂ρ)≤L*ENNReal.ofReal (ctx.positiveEnergy b v (i+1) P' Q')+E₁)
      (hdiscard : (∫⁻ z in B\W,f z ∂ρ)≤E₂),
      Nonempty (ActualLiteralFarBandOutput ctx mProf a₀ t₀ a b v i j P Q u₁ u₂ loss (E₁+E₂)) := by
  dsimp only
  intro hW hret hdiscard
  obtain ⟨P',Q',hP,hQ,hprefix,hret⟩ := hret
  refine ⟨⟨P',Q',hP,hQ,hprefix,?_⟩⟩
  unfold actualLiteralFarBandKernel
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let B := ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j
  let f := fun z=>‖shellOriginalInternalKernel ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i)
    (u₂.symbol ctx a₀ t₀ a i) ((2:ℝ)^v) (volume : Measure E).toSphere (volume : Measure E).toSphere z‖ₑ
  let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
  have hcover : W∪(B\W)=B := by
    ext z
    by_cases hz:z∈W
    · simpa [hz] using (show z∈B from hW hz)
    · simp [hz]
  change (∫⁻ z in B,f z ∂ρ)≤_
  rw [←hcover]
  calc
    _ ≤ (∫⁻ z in W,f z ∂ρ)+(∫⁻ z in B\W,f z ∂ρ) := lintegral_union_le f _ _
    _ ≤ (L*ENNReal.ofReal (ctx.positiveEnergy b v (i+1) P' Q')+E₁)+E₂ := add_le_add hret hdiscard
    _ ≤ _ := by rw [add_assoc]; exact add_le_add_right (mul_le_mul_right' hL _) _

/-- Actual retained stationary coefficient and actual coarse cell
counts give exactly the global-scale raw far-band coefficient.
No change to the original positive model mass occurs. -/
theorem actualLiteralFarBand_coarse_lead
    (ctx : ActualLiteralNamedContext E d N) (mProf : ℕ→ℝ)
    (a b v n n₁ n₂ Kdeg : ℕ) (hN : 0<N) (hbv : b≤v) (hd : (n:ℝ)=(d:ℝ)-1)
    (loss₁ loss₂ lossPoly K B₁ B₂ c : ℝ) (hK : 0≤K) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂) (hc : 0<c)
    (hcount₁ : (n₁:ℝ)≤((2:ℝ)^N)^(mProf b-mProf a+loss₁))
    (hcount₂ : (n₂:ℝ)≤((2:ℝ)^N)^(mProf b-mProf a+loss₂))
    (hpoly : K*(B₁*B₂)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)≤((2:ℝ)^N)^lossPoly) :
    (↑(n₁*n₂*(2*Kdeg+1)^(2*d)):ℝ≥0∞)*
      ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(((2:ℝ)^v/(2:ℝ)^b)^(-(n:ℝ))))*
        ((ctx.mass b)^4*((2:ℝ)^(v-b))⁻¹))≤
      actualLiteralFarBandLead ctx mProf a b v (loss₁+loss₂+lossPoly) := by
  let R := (2:ℝ)^N
  let I := mProf b-mProf a
  let δ := (v:ℝ)/N-(b:ℝ)/N
  have hR : 0<R := by dsimp [R]; positivity
  have hratio : R^δ=((2:ℝ)^v/(2:ℝ)^b) := by
    dsimp [δ]
    rw [Real.rpow_sub hR,actualDyadicSlack_eq N v hN,actualDyadicSlack_eq N b hN]
  have hpow₁ : R^(-((d:ℝ)-1)*δ)=((2:ℝ)^v/(2:ℝ)^b)^(-(n:ℝ)) := by
    rw [←hd,mul_comm,Real.rpow_mul hR.le,hratio]
  have hpow₂ : R^(-δ)=((2:ℝ)^(v-b))⁻¹ := by
    rw [Real.rpow_neg hR.le,hratio]
    have he : (2:ℝ)^v=(2:ℝ)^b*(2:ℝ)^(v-b) := by rw [←pow_add,Nat.add_sub_of_le hbv]
    rw [he,mul_div_cancel_left₀ _ (by positivity)]
  have hcount : ((n₁:ℝ)*(n₂:ℝ))≤R^(2*I+loss₁+loss₂) := by
    calc
      _ ≤ R^(I+loss₁)*R^(I+loss₂) := mul_le_mul hcount₁ hcount₂ (by positivity) (by positivity)
      _ = _ := by rw [←Real.rpow_add hR]; congr 1; ring
  rw [←ENNReal.ofReal_natCast (n₁*n₂*(2*Kdeg+1)^(2*d)),←ENNReal.ofReal_mul (by positivity)]
  unfold actualLiteralFarBandLead
  apply ENNReal.ofReal_le_ofReal
  push_cast
  push_cast at hpoly
  change (n₁:ℝ)*(n₂:ℝ)*(2*(Kdeg:ℝ)+1)^(2*d)*
      (K*(B₁*B₂)*(c^(-(n:ℝ))*(((2:ℝ)^v/(2:ℝ)^b)^(-(n:ℝ))))*
        ((ctx.mass b)^4*((2:ℝ)^(v-b))⁻¹))≤
    R^(2*I+(loss₁+loss₂+lossPoly))*R^(-((d:ℝ)-1)*δ)*(ctx.mass b)^4*R^(-δ)
  rw [←hpow₁,←hpow₂]
  calc
    _ = ((n₁:ℝ)*(n₂:ℝ))*(K*(B₁*B₂)*c^(-(n:ℝ))*((2*(Kdeg:ℝ)+1)^(2*d)))*
        (R^(-((d:ℝ)-1)*δ)*(ctx.mass b)^4*R^(-δ)) := by ring
    _ ≤ R^(2*I+loss₁+loss₂)*R^lossPoly*(R^(-((d:ℝ)-1)*δ)*(ctx.mass b)^4*R^(-δ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hcount hpoly (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      have he : R^(2*I+loss₁+loss₂)*R^lossPoly=R^(2*I+(loss₁+loss₂+lossPoly)) := by
        rw [←Real.rpow_add hR]
        congr 1
        ring
      rw [he]
      ring

end
end Falconer
