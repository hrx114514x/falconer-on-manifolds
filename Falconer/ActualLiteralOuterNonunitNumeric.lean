import Falconer.ActualHighJointANumeric
import Falconer.ActualBDegreeProfilePacket
open Set MeasureTheory
namespace Falconer
noncomputable section
/-- Actual outer A's fixed physical parent length need not be one.
Pay its possible radial prefactor by one slack factor and use the
true stationary quadratic scale phys*d₀ in the contraction. -/
theorem actualLiteralOuter_A_numeric_nonunit
    (N s c LD dim j:ℕ) (hN:0<N) (hc:c≤N) (h20:20*s≤N)
    (hY:c≤N-c+2*s) (hL:2*LD≤N+2*s)
    {d₀ aperture Aw err TA phys:ℝ} (hd₀:0<d₀) (hap:0<aperture)
    (hAw:1≤Aw) (herr:0≤err) (hphys:0<phys)
    (hPhysPay:phys≤((2:ℝ)^s))
    (hPay:8*Aw^2*(5+2*aperture⁻¹^2)≤(phys*d₀)*((2:ℝ)^s)^2)
    (hdPay:phys*d₀≤2*(2:ℝ)^N)
    (hOrder:2*(dim+2:ℕ)+2+4*err+(s:ℝ)/N+TA≤32*((s:ℝ)/N)*(j+1:ℕ))
    (massProduct:ℝ) (hmass0:0 ≤ massProduct) (hmass:massProduct≤((2:ℝ)^N)^(2*err)) :
    let R := (2:ℝ)^N
    let Z := (2:ℝ)^s
    let σ := (s:ℝ)/N
    let W := Aw*(1+rejectionSymbolBudget Z ((2:ℝ)^LD)+(rejectionCapRadius Z ((2:ℝ)^c) aperture)⁻¹+(2:ℝ)^c/Z^30)
    let qinv := 1/Z^16
    1≤W ∧ 0≤qinv ∧ qinv≤1 ∧ qinv≤R^(-(16*σ)) ∧
    W^2/((R/2)*phys*d₀)≤qinv ∧
    (dim+2:ℕ)+(2+4*err+σ+TA)/2≤(16*σ)*(j+1:ℕ) ∧
    W^(dim+2)≤R^((dim+2:ℕ):ℝ) ∧
    phys*(volume.restrict (Icc (R/2) (2*R))).real univ*massProduct^2≤R^(2+4*err+σ) := by
  dsimp only
  let R := (2:ℝ)^N
  let σ := (s:ℝ)/N
  have hOrder' : 2*(dim+2:ℕ)+2+4*err+(TA+σ)≤32*((s:ℝ)/N)*(j+1:ℕ) := by
    dsimp [σ]
    linarith only [hOrder]
  obtain ⟨hW,hq0,hq1,hqδ,hcontract,hord,hWpow,hLoss⟩ :=
    actual_high_joint_A_numeric N s 0 c N LD dim j hN (Nat.zero_le c) hc le_rfl
      (by simpa using h20) (by simpa using hY) (by simpa using hL)
      (mul_pos hphys hd₀) hap hAw herr (phys:=1) zero_lt_one (by norm_num) hPay hdPay hOrder'
      massProduct hmass0 hmass
  simp only [Nat.sub_zero,one_mul,mul_one] at hW hcontract hWpow hLoss
  refine ⟨hW,hq0,hq1,by simpa only [neg_mul] using hqδ,?_,?_,hWpow,?_⟩
  · convert hcontract using 1 <;> ring
  · dsimp [σ] at *
    linarith only [hord]
  · have hR:0<R := by dsimp [R]; positivity
    change phys*(volume.restrict (Icc (R/2) (2*R))).real univ*massProduct^2≤R^(2+4*err+σ)
    rw [Real.rpow_add hR]
    calc
      _ = phys*((volume.restrict (Icc (R/2) (2*R))).real univ*massProduct^2) := by ring
      _ ≤ R^σ*R^(2+4*err) := mul_le_mul
        (by rw [actualDyadicSlack_eq N s hN]; exact hPhysPay) hLoss (by positivity) (by positivity)
      _ = _ := by ring
/-- The actual B cap remainder absorbs the fixed nonunit parent
factor into the genuine fixed residual constant before N. -/
theorem actualLiteralOuter_cap_residual_nonunit
    (d:ℕ) {R Z Y aperture CB P dstep childScale:ℝ}
    (hR:1≤R) (hZ:1≤Z) (hY:0<Y) (hYR:Y≤R) (hap:0<aperture) (hCB:0≤CB) (hP:0<P)
    (hscale:R^dstep*childScale=(R/P)^d)
    (hpay:CB*(P^d)⁻¹*(16/aperture+17)^(2*d)≤R) :
    CB*R^dstep*childScale*(16/(rejectionCapRadius Z Y aperture)+1)^(2*d)≤R^((3*d+1:ℕ):ℝ) := by
  have H := actualB_cap_residual_budget (C:=CB*(P^d)⁻¹) (scale:=R^d) d hR hZ hY hYR hap
    (by positivity) (by positivity) le_rfl hpay
  calc
    _ = (CB*(P^d)⁻¹)*R^d*(16/(rejectionCapRadius Z Y aperture)+1)^(2*d) := by
      rw [show CB*R^dstep*childScale=CB*(R^dstep*childScale) by ring,hscale,div_pow,div_eq_mul_inv]
      ring
    _ ≤ _ := H
end
end Falconer
