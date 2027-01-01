import Falconer.ActualLiteralNamedPolyAbsorb
import Falconer.ActualBModelScalePacket
namespace Falconer
noncomputable section

/-- Fixed geometric coefficients from the literal low shell, high shell
transfer, near split, far band, and suffix localization. These are
selected after all orders and then absorbed at one depth threshold.
The high band count is at most N; the far band count is at most N+1.
The low coefficient uses common/2, never a whole σ at every low step. -/
theorem actualLiteral_local_payment_coefficients
    (d n k mOrder Kdeg : ℕ) (σ₀ common : ℝ)
    (hσ₀ : 0<σ₀) (hcommon : 0<common)
    (Cstar dmin dmax Cf Cword K Bc c Ksuffix : ℝ)
    (hCstar : 0≤Cstar) (hdmin : 0<dmin) (hdmax : 0<dmax) (hCf : 0≤Cf)
    (hCword : 0≤Cword) (hK : 0≤K) (hBc : 0≤Bc) (hc : 0<c) (hSuffix : 0≤Ksuffix) :
    ∃ N₀ : ℕ,∀ N≥N₀,∀ s:ℕ, 0<N → σ₀*(N:ℝ)≤s →
      let R := (2:ℝ)^N
      let σ := (s:ℝ)/N
      let Cpar := 2*Cf/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2)
      (∀ a v:ℕ,v≤N→
        Cpar*((dmin^(-(n:ℝ)/2))^2*(1+Cstar*((v-a:ℕ):ℝ)))≤R^(common/2)) ∧
      (∀ v t:ℕ,t≤N→Cpar*((t-v:ℕ):ℝ)≤R^σ) ∧
      (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword*Cword)^2≤R^σ ∧
      (((2*k+1:ℕ)^(2*d):ℕ):ℝ)≤R^σ ∧
      K*(Bc*Bc)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)≤R^σ ∧
      (N:ℝ)+1≤R^σ ∧
      Ksuffix≤R^σ ∧
      (∀ A:ℝ, Ksuffix*R^(A+506*σ)≤R^(A+507*σ)) ∧
      (∀ A H:ℝ,∀ v t:ℕ,t≤N→
        Cpar*((t-v:ℕ):ℝ)*R^(A+H)≤R^(A+H+σ)) ∧
      (∀ T:ℝ,σ≤1→∀ v t:ℕ,t≤N→Cpar*((t-v:ℕ):ℝ)*R^(-(T+1))≤R^(-T)) := by
  let Cpar := 2*Cf/((2/Real.pi)^2*(dmax^(-(n:ℝ)/2))^2)
  have hCpar : 0≤Cpar := by dsimp [Cpar]; positivity
  let C₁ : ℝ := (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(Cword*Cword)^2
  let C₂ : ℝ := (((2*k+1:ℕ)^(2*d):ℕ):ℝ)
  let C₃ : ℝ := K*(Bc*Bc)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)
  let Kall := Cpar+C₁+C₂+C₃+1+Ksuffix
  have hC₁ : 0≤C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0≤C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0≤C₃ := by dsimp [C₃]; positivity
  have hKall : 0≤Kall := by dsimp [Kall]; positivity
  obtain ⟨N₁,H₁⟩ := actualLiteral_low_coefficient_absorb Cstar dmin dmax Cf (common/2) n hCstar hdmin hdmax hCf (by positivity)
  obtain ⟨N₂,H₂⟩ := actualLiteral_dyadic_poly_absorb hKall hσ₀ 1
  refine ⟨max N₁ N₂,?_⟩
  intro N hN s hNp hs
  dsimp only
  let R := (2:ℝ)^N
  let σ := (s:ℝ)/N
  have hRp : 0<R := by dsimp [R]; positivity
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hσ : σ₀≤σ := (le_div_iff₀ (by positivity : 0<(N:ℝ))).mpr hs
  have hRσ : R^σ₀≤R^σ := Real.rpow_le_rpow_of_exponent_le hR hσ
  have hPay : Kall*((N:ℝ)+1)≤R^σ := (by simpa [R] using H₂ N (by omega) : Kall*((N:ℝ)+1)≤R^σ₀).trans hRσ
  have hN1 : 1≤(N:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hall : Kall≤R^σ := (le_mul_of_one_le_right hKall hN1).trans hPay
  have Hpar (v t:ℕ) (ht:t≤N) : Cpar*((t-v:ℕ):ℝ)≤R^σ := by
    have htv : ((t-v:ℕ):ℝ)≤(N:ℝ)+1 := by exact_mod_cast (show t-v≤N+1 by omega)
    exact (mul_le_mul (show Cpar≤Kall by dsimp [Kall]; linarith) htv (by positivity) hKall).trans hPay
  refine ⟨fun a v hv=>H₁ N (by omega) a v hv,Hpar,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (show C₁≤Kall by dsimp [Kall];linarith).trans hall
  · exact (show C₂≤Kall by dsimp [Kall];linarith).trans hall
  · exact (show C₃≤Kall by dsimp [Kall];linarith).trans hall
  · exact (le_mul_of_one_le_left (show 0≤(N:ℝ)+1 by positivity) (show 1≤Kall by dsimp [Kall];linarith)).trans hPay
  · exact (show Ksuffix≤Kall by dsimp [Kall];linarith).trans hall
  · intro A
    calc
      _ ≤ R^σ*R^(A+506*σ) := mul_le_mul_of_nonneg_right ((show Ksuffix≤Kall by dsimp [Kall];linarith).trans hall) (by positivity)
      _ = _ := by rw [←Real.rpow_add hRp] <;> congr 1 <;> ring
  · intro A H v t ht
    calc
      _ ≤ R^σ*R^(A+H) := mul_le_mul_of_nonneg_right (Hpar v t ht) (by positivity)
      _ = _ := by rw [←Real.rpow_add hRp] <;> congr 1 <;> ring
  · intro T hσ1 v t ht
    calc
      _ ≤ R^σ*R^(-(T+1)) := mul_le_mul_of_nonneg_right (Hpar v t ht) (by positivity)
      _ = R^(σ-(T+1)) := by rw [←Real.rpow_add hRp] <;> congr 1 <;> ring
      _ ≤ R^(-T) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
/-- The selected representative lies at least q from the current
start. Its actual direction drift is then smaller than the fixed
c-radius, uniformly once the rounded q ≥ κ N. -/
theorem actualLiteral_suffix_direction_eventual
    (κ Kdir c : ℝ) (hκ : 0<κ) (hK : 0≤Kdir) (hc : 0<c) :
    ∃ N₀:ℕ,∀ N≥N₀,0<N→∀ q a p:ℕ,κ*(N:ℝ)≤q→a+q≤p→
      Kdir*(2:ℝ)^(((a:ℝ)-p)/2)<4*c := by
  obtain ⟨N₀,H⟩ := actualLiteral_dyadic_poly_absorb (C:=Kdir/c) (by positivity) (show 0<κ/2 by positivity) 0
  refine ⟨N₀,?_⟩
  intro N hN hNp q a p hq hap
  have hq' : (a:ℝ)+q≤p := by exact_mod_cast hap
  have HH : Kdir/c≤((2:ℝ)^N)^(κ/2) := by simpa using H N hN
  have Hmul := (div_le_iff₀ hc).mp HH
  have Hpow : (2:ℝ)^(((a:ℝ)-p)/2)≤((2:ℝ)^N)^(-(κ/2)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hq,hq']
  have hp : 0<((2:ℝ)^N) := by positivity
  calc
    _ ≤ Kdir*((2:ℝ)^N)^(-(κ/2)) := mul_le_mul_of_nonneg_left Hpow hK
    _ ≤ (((2:ℝ)^N)^(κ/2)*c)*((2:ℝ)^N)^(-(κ/2)) := mul_le_mul_of_nonneg_right Hmul (by positivity)
    _ = c := by rw [mul_comm _ c,mul_assoc,←Real.rpow_add hp,show κ/2+ -(κ/2)=0 by ring,Real.rpow_zero,mul_one]
    _ < _ := by linarith

/-- The outer radial endpoint includes one extra anchor beyond the
two-sided descriptor family. Its genuine plus-one polynomial count,
rather than just the inner count, is paid at the rounded depth. -/
theorem actualLiteral_outer_mask_extra_eventual
    (σ₀ c CM : ℝ) (hσ₀ : 0<σ₀) (hc : 0<c) (hCM : 0≤CM) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ s:ℕ,0<N→σ₀*(N:ℝ)≤s→
      (((N+1)*((N+1)*2)+1:ℕ):ℝ)*CM≤c*(2:ℝ)^s := by
  obtain ⟨N₀,H⟩ := actualLiteral_dyadic_poly_absorb (C:=3*CM/c) (by positivity) hσ₀ 2
  refine ⟨N₀,?_⟩
  intro N hN s hNp hs
  have hR : 1≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hz : ((2:ℝ)^N)^σ₀≤(2:ℝ)^s := by
    rw [←actualDyadicSlack_eq N s hNp]
    exact Real.rpow_le_rpow_of_exponent_le hR ((le_div_iff₀ (by positivity : 0<(N:ℝ))).mpr hs)
  have h := (H N hN).trans hz
  have h' := mul_le_mul_of_nonneg_right h hc.le
  have hre : 3*CM/c*((N:ℝ)+1)^2*c=3*CM*((N:ℝ)+1)^2 := by field_simp [hc.ne'] <;> ring
  rw [hre] at h'
  push_cast
  have hN1 : 1≤(N:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hM : CM ≤ CM*((N:ℝ)+1)^2 :=
    le_mul_of_one_le_right hCM (one_le_pow₀ hN1)
  nlinarith only [h',hM]
end
end Falconer
