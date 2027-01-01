import Falconer.ActualLiteralNamedPolyAbsorb
import Falconer.ActualBModelScalePacket
open Set
open scoped BigOperators
set_option maxHeartbeats 3000000
namespace Falconer
noncomputable section

/-- Choose the actual A and B expansion orders from the lower
effective slack before any order-dependent analytic constants are chosen.
The two expansion remainders have room for the exact nonunit radial
scale and original model mass. -/
theorem actualLiteral_outer_orders (n:ℕ) (σ₀ target:ℝ) (hσ₀:0<σ₀) :
    ∃ j JB:ℕ,∀ σ err:ℝ, σ₀≤σ→σ≤1→0≤err→err≤σ→
    let TA := target+3
    let TB := target+7
    let TAp := target+2
    let TBp := target+2
    TAp+σ≤TA ∧ TBp+4*err+σ≤TB ∧ target+2*σ≤TAp ∧ target+2*σ≤TBp ∧
    ((3*(n+2)+1:ℕ):ℝ)+TB≤(26*σ)*(JB:ℝ) ∧
    2*(n+3:ℕ)+2+4*err+σ+TA≤32*σ*(j+1:ℕ) := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((2*((n+3:ℕ):ℝ)+7+(target+3))/(32*σ₀))
  obtain ⟨JB,hJB⟩ := exists_nat_gt ((((3*(n+2)+1:ℕ):ℝ)+(target+7))/(26*σ₀))
  refine ⟨j,JB,?_⟩
  intro σ err hσ hσ₁ he heσ
  dsimp only
  have hA := (div_lt_iff₀ (show 0<32*σ₀ by positivity)).mp hj
  have hB := (div_lt_iff₀ (show 0<26*σ₀ by positivity)).mp hJB
  have hAj : (j:ℝ)*σ₀≤(j:ℝ)*σ := mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg _)
  have hBj : (JB:ℝ)*σ₀≤(JB:ℝ)*σ := mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg _)
  push_cast at hA hB ⊢
  exact ⟨by linarith,by linarith,by linarith,by linarith,by nlinarith only [hB,hBj],
    by nlinarith only [hA,hAj,hσ₁,heσ,hσ₀,hσ]⟩

/-- A single eventual threshold for any finite family of coefficients,
including a uniform polynomial in the actual dyadic depth. The base is
the actual rounded slack s/N, not its unrounded precursor. -/
theorem actualLiteral_outer_finite_absorb (F:Finset ℝ) (k:ℕ) {σ₀:ℝ} (hσ₀:0<σ₀) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ σ:ℝ, σ₀≤σ→∀ x∈F,
      x*((N:ℝ)+1)^k≤((2:ℝ)^N)^σ ∧ x≤((2:ℝ)^N)^σ := by
  classical
  let C := 1+∑ x ∈ F,|x|
  have hC : 0≤C := by dsimp [C]; positivity
  obtain ⟨N₀,H⟩ := actualLiteral_dyadic_poly_absorb hC hσ₀ k
  refine ⟨N₀,?_⟩
  intro N hN σ hσ x hx
  have hxC : x≤C := by
    have Hx : |x|≤∑ y ∈ F,|y| :=
      Finset.single_le_sum (f:=fun y:ℝ=>|y|) (fun y _=>abs_nonneg y) hx
    dsimp only [C]
    linarith only [le_abs_self x,Hx]
  have hpow : 1≤((N:ℝ)+1)^k := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have Hbig : C*((N:ℝ)+1)^k≤((2:ℝ)^N)^σ :=
    (H N hN).trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hσ)
  exact ⟨(mul_le_mul_of_nonneg_right hxC (by positivity)).trans Hbig,
    hxC.trans ((le_mul_of_one_le_right hC hpow).trans Hbig)⟩

/-- All order-dependent fixed constants, including the nonunit physical
parent factor P, are paid after the previous order selection, by a
single sufficiently large actual rounded depth. -/
theorem actualLiteral_outer_fixed_budgets
    (n j JB mOrder:ℕ) (σ₀ base Bdiam MB ctest aperture Aw Jtest CM CW phys d₀ CB Cinv lead:ℝ)
    (hσ₀:0<σ₀) (hσ₁:σ₀≤1) (hbase:0<base) (hctest:0<ctest)
    (hap:0<aperture) (hCM:0≤CM) (hphys:0<phys) (hd₀:0<d₀) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ s:ℕ,0<N→σ₀≤(s:ℝ)/N→(s:ℝ)/N≤1→
    let R := (2:ℝ)^N
    let Z := (2:ℝ)^s
    let P := phys⁻¹
    (((N+1)*((N+1)*2)+1:ℕ):ℝ)*CM≤ctest*Z ∧
    4*ctest*(MB*Bdiam)*Jtest≤Z^450 ∧
    16*MB*Bdiam*((n+1:ℕ)+1)≤Z^20 ∧
    2+MB*Bdiam≤Z^470 ∧
    (16/base+3)^(n+2)≤Z ∧
    CB*(P^(n+2))⁻¹*(16/aperture+17)^(2*(n+2))≤R ∧
    ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(CW*CW)^2≤Z ∧
    P^(n+2)*(4*Aw*(aperture⁻¹+5))^JB≤Z ∧
    2*P^(n+2)*((Cinv*d₀^(-((n+1:ℕ):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2≤Z ∧
    phys≤Z ∧
    8*Aw^2*(5+2*aperture⁻¹^2)≤(phys*d₀)*Z^2 ∧
    phys*d₀≤2*R ∧
    lead≤Z := by
  classical
  let P := phys⁻¹
  let F : Finset ℝ := {3*CM/ctest,4*ctest*(MB*Bdiam)*Jtest,16*MB*Bdiam*((n+1:ℕ)+1),
    2+MB*Bdiam,(16/base+3)^(n+2),CB*(P^(n+2))⁻¹*(16/aperture+17)^(2*(n+2)),
    ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(CW*CW)^2,
    P^(n+2)*(4*Aw*(aperture⁻¹+5))^JB,
    2*P^(n+2)*((Cinv*d₀^(-((n+1:ℕ):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2,
    phys,(8*Aw^2*(5+2*aperture⁻¹^2))/(phys*d₀),phys*d₀,lead}
  obtain ⟨N₀,H⟩ := actualLiteral_outer_finite_absorb F 2 hσ₀
  refine ⟨N₀,?_⟩
  intro N hN s hNp hσ hσmax
  dsimp only
  let R := (2:ℝ)^N
  let Z := (2:ℝ)^s
  have hZeq : R^((s:ℝ)/N)=Z := actualDyadicSlack_eq N s hNp
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hZ : 1≤Z := one_le_pow₀ (by norm_num)
  have hZR : Z≤R := by
    rw [←hZeq]
    exact (Real.rpow_le_rpow_of_exponent_le hR hσmax).trans_eq (Real.rpow_one R)
  have hfix (x:ℝ) (hx:x∈F) : x≤Z := by
    rw [←hZeq]
    exact (H N hN _ hσ x hx).2
  have hpoly : (3*CM/ctest)*((N:ℝ)+1)^2≤Z := by
    rw [←hZeq]
    exact (H N hN _ hσ _ (by simp [F])).1
  have hcount : (((N+1)*((N+1)*2)+1:ℕ):ℝ)*CM≤ctest*Z := by
    have hpoly'' : 3*CM*((N:ℝ)+1)^2≤ctest*Z := by
      rw [mul_comm ctest Z]
      apply (div_le_iff₀ hctest).mp
      convert hpoly using 1 <;> ring
    push_cast
    have hN0 : 0≤(N:ℝ) := Nat.cast_nonneg _
    have hh : ((N:ℝ)+1)*(((N:ℝ)+1)*2)+1≤3*((N:ℝ)+1)^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hh hCM).trans (by convert hpoly'' using 1 <;> ring)
  have hmul : 8*Aw^2*(5+2*aperture⁻¹^2)≤(phys*d₀)*Z^2 := by
    have HH := hfix ((8*Aw^2*(5+2*aperture⁻¹^2))/(phys*d₀)) (by simp [F])
    exact ((div_le_iff₀ (mul_pos hphys hd₀)).mp HH).trans
      (by rw [mul_comm Z]; exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hZ (show 1≤2 by decide)) (by positivity))
  have hZpow (m : ℕ) (hm : 1 ≤ m) : Z ≤ Z^m := by simpa using pow_le_pow_right₀ hZ hm
  exact ⟨hcount,
    (hfix (4*ctest*(MB*Bdiam)*Jtest) (by simp [F])).trans (hZpow 450 (by decide)),
    (hfix (16*MB*Bdiam*((n+1:ℕ)+1)) (by simp [F])).trans (hZpow 20 (by decide)),
    (hfix (2+MB*Bdiam) (by simp [F])).trans (hZpow 470 (by decide)),
    hfix ((16/base+3)^(n+2)) (by simp [F]),
    (hfix (CB*(P^(n+2))⁻¹*(16/aperture+17)^(2*(n+2))) (by simp [F])).trans hZR,
    hfix (((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(CW*CW)^2) (by simp [F]),
    hfix (P^(n+2)*(4*Aw*(aperture⁻¹+5))^JB) (by simp [F]),
    hfix (2*P^(n+2)*((Cinv*d₀^(-((n+1:ℕ):ℝ)/2))*((2:ℝ)^(4*(j+1)+(n+2))))^2) (by simp [F]),
    hfix phys (by simp [F]),hmul,
    (hfix (phys*d₀) (by simp [F])).trans (hZR.trans (by linarith)),hfix lead (by simp [F])⟩
end
end Falconer
