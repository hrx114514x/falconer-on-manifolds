import Falconer.ActualProjectionGoodSetMarkov

open scoped ENNReal
namespace Falconer
noncomputable section

/-- Explicit original projection Markov scale payment. A fixed
constant and one extra R^σ in the threshold make the bad angular
mass ≤R^-σ. All broadened test-width, angular-cap and dyadic-count
losses are visible, rather than hidden in the profile exponent. -/
theorem actual_projection_markov_numeric
    {R σ k loss H a₀ W₀ K₀ L₀ C S : ℝ}
    (hR : 1≤R) (hσ : 0≤σ) (hk : 0≤k) (hloss : 0≤loss)
    (hH : 0<H) (ha₀ : 0<a₀) (hW₀ : 0≤W₀)
    (hK₀ : 0≤K₀) (hL₀ : 0≤L₀) (hC : 0≤C)
    {a W K L n bad : ℝ} (ha : a₀≤a)
    (hW : 0≤W) (hK : 0≤K) (hL : 0≤L) (hn : 0≤n) (hbad : 0≤bad)
    (hWb : W≤W₀*H⁻¹*R^(500*σ))
    (hKb : K≤K₀*R^(k+loss)) (hLb : L≤L₀*R^σ) (hnb : n≤R^σ)
    (hmarkov : let Q := ((2+2*W₀/a₀)*(1+C*K₀*L₀*2^S))/((2/Real.pi)^2)
        *R^(k+loss+503*σ)
      (2/Real.pi)^2*(Q*H⁻¹)*bad≤(2/H+2*W/a)*(1+n*C*K*(L*2^S))) :
    bad≤R^(-σ) := by
  let B := 2+2*W₀/a₀
  let P := 1+C*K₀*L₀*2^S
  let F := B*P*H⁻¹
  have hB : 0<B := by dsimp [B]; positivity
  have hP : 0<P := by dsimp [P]; positivity
  have hF : 0<F := by dsimp [F]; positivity
  have ha' : 0<a := ha₀.trans_le ha
  have hWdiv : W/a≤W₀*a₀⁻¹*H⁻¹*R^(500*σ) := by
    calc
      _ ≤ W/a₀ := div_le_div_of_nonneg_left hW ha₀ ha
      _ ≤ (W₀*H⁻¹*R^(500*σ))/a₀ := div_le_div_of_nonneg_right hWb ha₀.le
      _ = _ := by ring
  have hRp : 1≤R^(500*σ) := Real.one_le_rpow hR (by positivity)
  have hU : 2/H+2*W/a≤B*H⁻¹*R^(500*σ) := by
    have hscale : 2*H⁻¹≤2*H⁻¹*R^(500*σ) := by nlinarith [mul_nonneg (by positivity : 0≤2*H⁻¹) (sub_nonneg.mpr hRp)]
    dsimp [B]
    simp only [div_eq_mul_inv] at hWdiv ⊢
    nlinarith
  have hRp' : 1≤R^(k+loss+2*σ) := Real.one_le_rpow hR (by positivity)
  have hV : 1+n*C*K*(L*2^S)≤P*R^(k+loss+2*σ) := by
    have H₁ : n*C*K*(L*2^S)≤R^σ*C*(K₀*R^(k+loss))*(L₀*R^σ*2^S) := by
      gcongr
    have H₂ : R^σ*C*(K₀*R^(k+loss))*(L₀*R^σ*2^S)=
        C*K₀*L₀*2^S*R^(k+loss+2*σ) := by
      have hpow2 : R^(k+loss+2*σ)=R^(k+loss)*R^σ*R^σ := by
        rw [show k+loss+2*σ=(k+loss+σ)+σ by ring,
          Real.rpow_add (zero_lt_one.trans_le hR) (k+loss+σ) σ,
          Real.rpow_add (zero_lt_one.trans_le hR) (k+loss) σ]
      rw [hpow2]
      ring
    rw [H₂] at H₁
    dsimp [P]
    linarith
  have hM : F*R^(k+loss+503*σ)*bad≤F*R^(k+loss+502*σ) := by
    have hQ : (2/Real.pi)^2 ≠ 0 := by positivity
    dsimp only at hmarkov
    have Hleft : (2/Real.pi)^2*
        (((2+2*W₀/a₀)*(1+C*K₀*L₀*2^S))/((2/Real.pi)^2)*
          R^(k+loss+503*σ)*H⁻¹)*bad = F*R^(k+loss+503*σ)*bad := by
      dsimp [F,B,P]
      field_simp
      <;> ring
    rw [Hleft] at hmarkov
    refine hmarkov.trans ((mul_le_mul hU hV (by positivity) (by positivity)).trans_eq ?_)
    dsimp [F]
    have hpow3 : R^(k+loss+502*σ)=R^(500*σ)*R^(k+loss+2*σ) := by
      rw [show k+loss+502*σ=500*σ+(k+loss+2*σ) by ring,
        Real.rpow_add (zero_lt_one.trans_le hR) (500*σ) (k+loss+2*σ)]
    rw [hpow3]
    ring
  have H := (mul_le_mul_left hF).mp (by simpa only [mul_assoc] using hM)
  have hp : 0<R^(k+loss+503*σ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _
  have hpow : R^(k+loss+503*σ)*R^(-σ)=R^(k+loss+502*σ) := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hR)]
    congr 1
    ring
  exact (mul_le_mul_left hp).mp (H.trans_eq hpow.symm)
end
end Falconer
