import Falconer.ActualDescriptorSymbolBudget
import Falconer.ActualBCanonicalNumbers
import Falconer.ActualBDegreeBudgets
import Falconer.ActualDirectionBuffer
open Set
namespace Falconer
noncomputable section

/-- All actual B geometry and joint derivative scales at literal
dyadic depths. In particular both test-width, cap, center, inverse
lattice and rejection denominator premises of the canonical rule
are chosen here, rather than assumed for each transition. Fixed
large-R constants are displayed explicitly. -/
theorem actualB_dyadic_geometry_packet
    {R σ : ℝ} (hR : 1≤R) (hσ : 0≤σ)
    (s n a p v g₁ g₂ L level : ℕ) (hZpow : R^σ=(2:ℝ)^s)
    (ha₁ : a≤g₁) (ha₂ : a≤g₂) (hg₁ : g₁≤p) (hg₂ : g₂≤p) (hpv : p≤v)
    (hX : 10*s≤v-p) (hY : p-a≤v-p+2*s) (hL : L≤v-p+2*s)
    {base Bdiam M c aperture Aw Ccap Jtest Wmask : ℝ}
    (hbase : 0<base) (hB : 0≤Bdiam) (hM : 0≤M) (hc : 0<c)
    (hap : 0<aperture) (hap₁ : aperture≤1) (hAw : 1≤Aw) (hCcap : 0≤Ccap)
    (hcapAw : Ccap≤Aw) (hdiamAw : 3*Bdiam≤Aw) (hJ : 0<Jtest)
    (hi : ((level+1:ℕ):ℝ)≤Jtest)
    (hmask : Wmask≤rejectionSymbolBudget ((2:ℝ)^s) ((2:ℝ)^L))
    (hsmall : 4*c*(M*Bdiam)*Jtest≤((2:ℝ)^s)^450)
    (hpay : 16*M*Bdiam*((n+1:ℕ)+1)≤((2:ℝ)^s)^20)
    (hpayW : 2+M*Bdiam≤((2:ℝ)^s)^470) :
    let Z := (2:ℝ)^s
    let P := (2:ℝ)^p
    let A := (2:ℝ)^a
    let X := (2:ℝ)^(v-p)
    let Y := (2:ℝ)^(p-a)
    let Lscale := (2:ℝ)^L
    let Freq := (2:ℝ)^v
    let τ := Z^30/P
    let δ := rejectionCapRadius Z Y aperture
    let W := Aw*(1+rejectionSymbolBudget Z Lscale+δ⁻¹+Y/Z^30)
    Z^10≤X ∧ 0<Y ∧ Y≤X*Z^2 ∧ 0≤Lscale ∧ Lscale≤X*Z^2 ∧ Freq*τ=X*Z^30 ∧
    0<τ ∧ 0<δ ∧ δ≤1 ∧ 1≤W ∧ Wmask≤W ∧ Ccap*δ⁻¹≤W ∧
    4*c*(M*Bdiam)*R^(50*σ)≤R^(500*σ)/Jtest ∧
    M*(4*(Bdiam/P)+(Bdiam/A)*δ+(Bdiam/A)*δ)≤τ/2 ∧
    M*(2*(Bdiam/P)+(Bdiam/A)*δ)≤τ/(2*((n+1:ℕ)+1)) ∧
    2*(Bdiam/P)+Bdiam/A≤W*τ ∧
    τ+τ+M*(Bdiam/(2:ℝ)^g₁)*δ≤directionTestWidth R σ Jtest (level+1:ℕ) p ∧
    τ+τ+M*(Bdiam/(2:ℝ)^g₂)*δ≤directionTestWidth R σ Jtest (level+1:ℕ) p ∧
    ∃ k:ℕ, (base/P)⁻¹*(4*(2*τ))≤(k:ℝ) ∧
      ((2*k+1:ℕ):ℝ)^(n+2)≤(16/base+3)^(n+2)*Z^(30*(n+2)) := by
  dsimp only
  let Z := (2:ℝ)^s
  let P := (2:ℝ)^p
  let A := (2:ℝ)^a
  let X := (2:ℝ)^(v-p)
  let Y := (2:ℝ)^(p-a)
  let Lscale := (2:ℝ)^L
  let τ := Z^30/P
  let δ := rejectionCapRadius Z Y aperture
  let W := Aw*(1+rejectionSymbolBudget Z Lscale+δ⁻¹+Y/Z^30)
  have hZ : 1≤Z := one_le_pow₀ (by norm_num)
  have hz : 0<Z := zero_lt_one.trans_le hZ
  have hP : 0<P := by dsimp [P]; positivity
  have hA : 0<A := by dsimp [A]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hl : 0≤Lscale := by dsimp [Lscale]; positivity
  have hX' : Z^10≤X := by
    dsimp [Z,X]; rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hY' : Y≤X*Z^2 := by
    dsimp [Y,X,Z]; rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hL' : Lscale≤X*Z^2 := by
    dsimp [Lscale,X,Z]; rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hYeq : P/A=Y := by
    dsimp [P,A,Y]
    rw [←Nat.sub_add_cancel (ha₁.trans hg₁),pow_add,mul_div_cancel_right₀ _ (by positivity)]
    congr 1 <;> omega
  have hXeq : (2:ℝ)^v/P=X := by
    dsimp [P,X]
    rw [←Nat.sub_add_cancel hpv,pow_add,mul_div_cancel_right₀ _ (by positivity)]
    congr 1 <;> omega
  have hVτ : (2:ℝ)^v*τ=X*Z^30 := by
    dsimp [τ]
    rw [show (2:ℝ)^v*(Z^30/P)=((2:ℝ)^v/P)*Z^30 by ring,hXeq]
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hδ : 0<δ := rejectionCapRadius_pos hz hy hap
  have hδ₁ : δ≤1 := (min_le_left _ _).trans hap₁
  obtain ⟨hW,hWM,hWcap,hWdiam⟩ := actualB_joint_W_selection hZ hy hl hap hAw hCcap hcapAw hB hdiamAw hmask
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hpow (k:ℕ) : R^((k:ℝ)*σ)=Z^k := by
    rw [mul_comm,Real.rpow_mul_natCast hRp.le,hZpow]
  have hsmall' : 4*c*(M*Bdiam)*R^(50*σ)≤R^(500*σ)/Jtest := by
    rw [show (50:ℝ)*σ=((50:ℕ):ℝ)*σ by norm_num,hpow,
      show (500:ℝ)*σ=((500:ℕ):ℝ)*σ by norm_num,hpow]
    apply (le_div_iff₀ hJ).mpr
    calc
      _ = (4*c*(M*Bdiam)*Jtest)*Z^50 := by ring
      _ ≤ Z^450*Z^50 := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by rw [←pow_add]
  have hgeom := bCanonical_rejection_geometry (Z:=Z) (P:=P) (A:=A) (B:=Bdiam) (M:=M) (c:=aperture)
    (K:=((n+1:ℕ):ℝ)) (W:=W) (L:=Lscale) hZ hP hA hB hM hap (by positivity) hl hpay
    (by rwa [hYeq])
  rw [hYeq] at hgeom
  have hwidth (g:ℕ) (hg:a≤g) :
      τ+τ+M*(Bdiam/(2:ℝ)^g)*δ≤directionTestWidth R σ Jtest (level+1:ℕ) p := by
    have HH := bCanonical_retained_width (Z:=Z) (P:=P) (A:=A) (G:=(2:ℝ)^g) (B:=Bdiam) (M:=M)
      (c:=aperture) (J:=Jtest) (i:=((level+1:ℕ):ℝ)) hZ hP hA
      (pow_le_pow_right₀ (by norm_num) hg) hB hM hap hJ hi hpayW
    rw [hYeq] at HH
    have he : directionTestWidth R σ Jtest (level+1:ℕ) p=(2-((level+1:ℕ):ℝ)/Jtest)*(Z^500/P) := by
      unfold directionTestWidth
      rw [show (500:ℝ)*σ=((500:ℕ):ℝ)*σ by norm_num,hpow,
        Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
      dsimp [P]
      ring
    rw [he]
    simpa [τ,δ,two_mul] using HH
  obtain ⟨k,hk,hkcost⟩ := bCanonical_lattice_tolerance hZ hP hbase (n+2)
  exact ⟨hX',hy,hY',hl,hL',hVτ,hτ,hδ,hδ₁,hW,hWM,hWcap,hsmall',hgeom.1,hgeom.2.1,hgeom.2.2,
    hwidth g₁ ha₁,hwidth g₂ ha₂,k,hk,hkcost⟩
end
end Falconer
