import Falconer.RenScalarFejerUniformTail
import Mathlib.Data.Real.Pi.Bounds

namespace Falconer
noncomputable section
open Finset Set Filter
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

def renFiniteProductValue {ι : Type*} (x : ι→ℝ) (k : ℕ) (f : Fin k→ι) : ℝ :=
  ∏ i,x (f i)

def renFinitePairMass {ι : Type*} [Fintype ι] (w x : ι→ℝ) (r : ℝ) : ℝ :=
  ∑ i, w i * ∑ j, if |x i-x j| ≤ r then w j else 0

/-- Finite form of Bourgain–Dyatlov Proposition 3.2
(arXiv:1704.02909, §3; Bourgain 2010 Lemma 8.43). This is the
explicit deep multiplicative Fourier-decay input. The rest of this
module proves the interval consequence, not this input. -/
def renRealProductFourierDecay (α C₀ : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ β C₁ : ℝ, 0 < β ∧ 0 < C₁ ∧
    ∀ {ι : Type} [Fintype ι] (w x : ι→ℝ) (η : ℝ),
      1 ≤ |η| →
      (∀ i, 1 ≤ x i ∧ x i ≤ 2) → (∀ i,0 ≤ w i) → (∑ i,w i)=1 →
      (∀ r, C₀/|η| ≤ r → r ≤ C₀⁻¹*|η|^(-β) →
        renFinitePairMass w x r ≤ C₀*r^α) →
      ‖renFiniteChar (renFiniteSumWeight w k) (renFiniteProductValue x k)
        (2*Real.pi*η)‖ ≤ C₁*|η|^(-β)

theorem renFinitePairMass_of_balls {ι : Type*} [Fintype ι]
    (w x : ι→ℝ) (hw : ∀ i,0 ≤ w i) (ht : ∑ i,w i=1) {r C α : ℝ}
    (hball : ∀ c : ℝ, (∑ j, if |x j-c| ≤ r then w j else 0) ≤ C*r^α) :
    renFinitePairMass w x r ≤ C*r^α := by
  unfold renFinitePairMass
  calc
    _  ≤  ∑ i,w i*(C*r^α) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      simpa [abs_sub_comm] using hball (x i)
    _ = _ := by rw [←Finset.sum_mul,ht,one_mul]

theorem renFiniteChar_rescale {ι : Type*} [Fintype ι]
    (w x : ι→ℝ) (a ξ : ℝ) :
    renFiniteChar w (fun i => a*x i) ξ = renFiniteChar w x (ξ*a) := by
  unfold renFiniteChar
  apply Finset.sum_congr rfl
  intro i _
  congr 2  <;> ring

/-- Actual finite multiplicative Fourier decay implies a uniform
positive-length interval densely covered by fixed-length sums of
products and their differences, at a polynomially small mesh.
The proof uses only the verified finite Fejér identities and the
explicit deep decay premise. All tuple indices remain original. -/
theorem renFiniteProduct_dense_interval {α C₀ : ℝ}
    (hα : 0 < α) (hC₀ : 2 ≤ C₀)
    (hFourier : renRealProductFourierDecay α C₀) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ ∃ r₀ ω : ℝ, 0 < r₀ ∧ 0 < ω ∧
    ∃ N₀ : ℕ, ∀ {ι : Type} [Fintype ι] (w x : ι→ℝ)
      (σ : ℝ) (N : ℕ), 0 < σ → 0 < N → N₀ ≤ N → σ ≤ (N:ℝ)⁻¹ →
      (∀ i,1 ≤ x i ∧ x i ≤ 2) → (∀ i,0 ≤ w i) → (∑ i,w i)=1 →
      (∀ r, σ ≤ r → r ≤ 1 → renFinitePairMass w x r ≤ C₀*r^α) →
      ∀ t : ℝ, |t| ≤ r₀ →
      ∃ f g : Fin m→Fin k→ι,
        |t-((∑ i,∏ j,x (f i j))-(∑ i,∏ j,x (g i j)))| ≤ (N:ℝ)^(-1/4:ℝ)/ω := by
  obtain ⟨k,hk,β,C₁,hβ,hC₁,hdec⟩ := hFourier
  obtain ⟨m,hmβ⟩ := exists_nat_ge (1/β+1)
  have hmR : (0:ℝ) < m := by
    have hp : 0 < 1/β+1 := by positivity
    exact hp.trans_le hmβ
  have hm : 0 < m := by exact_mod_cast hmR
  have hp : 1 < 2*(m:ℝ)*β := by
    have H := mul_le_mul_of_nonneg_right hmβ hβ.le
    rw [add_mul,one_mul,div_mul_cancel₀ _ hβ.ne'] at H
    nlinarith
  let P := (m:ℝ)*(2:ℝ)^k
  have hP : 0 < P := by dsimp [P]; positivity
  let ω := min 1 (Real.pi/(4*P))
  have hω : 0 < ω := lt_min zero_lt_one (by positivity)
  have hω1 : ω ≤ 1 := min_le_left _ _
  have hωP : ω*P ≤ Real.pi/4 := by
    have H := (le_div_iff₀ (by positivity : 0 < 4*P)).mp (min_le_right (1:ℝ) (Real.pi/(4*P)))
    nlinarith
  let a := ω/(2*Real.pi)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    apply (div_le_one (by positivity)).mpr
    linarith [Real.pi_gt_three]
  let J₀ := a⁻¹
  let C₂ := (C₁*a^(-β))^(2*m)
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  obtain ⟨J,hJ,hJ1,hTail⟩ :=
    renFiniteFejer_uniform_decay_cutoff (C:=C₂) (p:=2*(m:ℝ)*β)
      (J₀:=J₀) hC₂ hp (by dsimp [J₀]; positivity)
  let r₀ := Real.pi/(2*J*ω)
  have hJ0 : 0 < J := by linarith
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge ((4*Real.pi^2)^2)
  refine ⟨k,m,hk,hm,r₀,ω,hr₀,hω,N₀,?_⟩
  intro ι _ w x σ N hσ hN hNN hσN hx hw ht hpair t htarg
  let V := renFiniteProductValue x k
  let W := renFiniteSumWeight w k
  let X := renFiniteSumValue V m
  let U := renFiniteSumWeight W m
  let Y := fun f => ω*X f
  have hW : ∀ f,0 ≤ W f := renFiniteSumWeight_nonneg w hw k
  have hWt : ∑ f,W f=1 := renFiniteSumWeight_total w ht k
  have hU : ∀ f,0 ≤ U f := renFiniteSumWeight_nonneg W hW m
  have hUt : ∑ f,U f=1 := renFiniteSumWeight_total W hWt m
  have hV (f : Fin k→ι) : 0 ≤ V f ∧ V f ≤ (2:ℝ)^k := by
    constructor
    · exact Finset.prod_nonneg fun i _ => (zero_le_one.trans (hx (f i)).1)
    · calc
        _  ≤  ∏ _i : Fin k, (2:ℝ) := Finset.prod_le_prod
          (fun i _ => zero_le_one.trans (hx (f i)).1) (fun i _ => (hx (f i)).2)
        _ = _ := by simp
  have hX (f : Fin m→Fin k→ι) : 0 ≤ X f ∧ X f ≤ P := by
    constructor
    · exact Finset.sum_nonneg fun i _ => (hV (f i)).1
    · calc
        _  ≤  ∑ _i : Fin m, (2:ℝ)^k := Finset.sum_le_sum fun i _ => (hV (f i)).2
        _ = _ := by simp [P,nsmul_eq_mul]
  have hdec' (n : ℤ) (hn : J₀ < |(n:ℝ)|) (hnN : |(n:ℝ)| ≤ (N:ℝ)) :
      ‖renFiniteChar U Y n‖^2 ≤ C₂*|(n:ℝ)|^(-(2*(m:ℝ)*β)) := by
    let η := (n:ℝ)*a
    have hη : 1 ≤ |η| := by
      dsimp [η]
      rw [abs_mul,abs_of_pos ha]
      calc
        _ = a⁻¹*a := (inv_mul_cancel₀ ha.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (show a⁻¹≤|(n:ℝ)| from hn.le) ha.le
    have hηN : |η| ≤ N := by
      dsimp [η]
      rw [abs_mul,abs_of_pos ha]
      exact (mul_le_of_le_one_right (abs_nonneg _) ha1).trans hnN
    have he : 2*Real.pi*η=(n:ℝ)*ω := by
      dsimp [η,a]
      field_simp [Real.pi_pos.ne']  <;> ring
    have hpair' (r : ℝ) (hr : C₀/|η| ≤ r) (hr' : r ≤ C₀⁻¹*|η|^(-β)) :
        renFinitePairMass w x r ≤ C₀*r^α := by
      apply hpair
      · apply hσN.trans
        apply le_trans _ hr
        rw [←one_div]
        apply (div_le_div_of_nonneg_left (by norm_num) (by linarith : 0 < |η|) hηN).trans
        exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)
      · apply hr'.trans
        have H := Real.rpow_le_one_of_one_le_of_nonpos hη (neg_nonpos.mpr hβ.le)
        have H' : C₀⁻¹ ≤ 1 := (inv_le_one₀ (by linarith : 0 < C₀)).mpr (by linarith)
        exact mul_le_one₀ H' (by positivity) H
    have H := hdec w x η hη hx hw ht hpair'
    rw [he] at H
    change ‖renFiniteChar W V ((n:ℝ)*ω)‖ ≤ _ at H
    have he' : ‖renFiniteChar W V ((n:ℝ)*ω)‖ ≤ (C₁*a^(-β))*|(n:ℝ)|^(-β) := by
      apply H.trans_eq
      dsimp [η]
      rw [abs_mul,abs_of_pos ha,Real.mul_rpow (abs_nonneg _) ha.le]
      ring
    rw [renFiniteChar_rescale,renFiniteChar_sum_power,norm_pow]
    calc
      _ = ‖renFiniteChar W V ((n:ℝ)*ω)‖^(2*m) := by rw [←pow_mul,Nat.mul_comm]
      _  ≤  ((C₁*a^(-β))*|(n:ℝ)|^(-β))^(2*m) :=
        pow_le_pow_left₀ (norm_nonneg _) he' _
      _ = _ := by
        dsimp [C₂]
        rw [mul_pow,←Real.rpow_mul_natCast (abs_nonneg _)]
        congr 2
        push_cast
        ring
  have hJt : J*|ω*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hω]
    have H := mul_le_mul_of_nonneg_left htarg (by positivity : 0 ≤ J*ω)
    dsimp [r₀] at H
    have he : J*ω*(Real.pi/(2*J*ω))=Real.pi/2 := by
      field_simp [hJ0.ne',hω.ne']  <;> ring
    rw [he] at H
    nlinarith
  have hwrap (f g : Fin m→Fin k→ι) : |ω*t-(Y f-Y g)| ≤ Real.pi := by
    have hf := hX f
    have hg := hX g
    have hfg : |X f-X g| ≤ P := abs_le.mpr ⟨by linarith,by linarith⟩
    have hY : |Y f-Y g| ≤ Real.pi/4 := by
      dsimp [Y]
      rw [←mul_sub,abs_mul,abs_of_pos hω]
      exact (mul_le_mul_of_nonneg_left hfg hω.le).trans hωP
    have ht' : |ω*t| ≤ Real.pi/2 := by
      have H := mul_le_mul_of_nonneg_right hJ1 (abs_nonneg (ω*t))
      linarith
    exact (show |ω*t-(Y f-Y g)|≤|ω*t|+|Y f-Y g| by
      simpa [abs_sub_comm] using abs_sub_le (ω*t) 0 (Y f-Y g)).trans (by linarith [Real.pi_pos])
  let ρ := (N:ℝ)^(-1/4:ℝ)
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hNlarge : (4*Real.pi^2)^2 ≤ (N:ℝ) :=
    hN₀.trans (by exact_mod_cast hNN)
  have hρsmall : Real.pi^2/((N:ℝ)*ρ^2) ≤ 1/4 := by
    have hNhalf : 4*Real.pi^2  ≤  (N:ℝ)^(1/2:ℝ) := by
      have H := Real.rpow_le_rpow (by positivity : 0 ≤ (4*Real.pi^2)^2) hNlarge
        (by norm_num : (0:ℝ) ≤ 1/2)
      rw [←Real.rpow_natCast (4*Real.pi^2) 2,←Real.rpow_mul (by positivity)] at H
      norm_num at H
      exact H
    have hE : (N:ℝ)*ρ^2=(N:ℝ)^(1/2:ℝ) := by
      dsimp [ρ]
      rw [←Real.rpow_mul_natCast hNpos.le]
      calc
        _ = (N:ℝ)^(1:ℝ)*(N:ℝ)^((-1/4:ℝ)*(2:ℝ)) := by simp
        _ = _ := by rw [←Real.rpow_add hNpos]; norm_num
    apply (div_le_iff₀ (by positivity)).mpr
    rw [hE]
    linarith
  obtain ⟨f,g,hfg⟩ := renFiniteFejer_support_dense U Y N hN hJ0.le hJt hρ hρsmall
    hU hUt hwrap (hTail U Y N hdec')
  refine ⟨f,g, (le_div_iff₀ hω).mpr ?_⟩
  have he : ω*t-(Y f-Y g)=ω*(t-((∑ i,∏ j,x (f i j))-(∑ i,∏ j,x (g i j)))) := by
    dsimp [Y,X,V,renFiniteSumValue,renFiniteProductValue]
    ring
  rw [he,abs_mul,abs_of_pos hω] at hfg
  simpa [ρ,mul_comm] using hfg

end
end Falconer
