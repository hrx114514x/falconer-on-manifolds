import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Numerical exponents in Ren §3.2 after finite incidence and multilinear
Kakeya. Here R = δ⁻¹, m = k+2, and q is the dimension-dependent power in
the two-point bush multiplicity bound. The analytic Kakeya inequality
is an explicit premise, never asserted as a theorem of this file. -/
open Filter
namespace Falconer
noncomputable section

def renFurstBushLoss (q : ℝ) : ℝ := 4+2*q
def renFurstDegreeLoss (q : ℝ) : ℝ := 2+2*q
def renFurstPlateChoice (q : ℝ) : ℝ := 9+2*q
def renFurstTupleLoss (m q : ℝ) : ℝ := (m+1)*renFurstBushLoss q+m
def renFurstKakeyaLoss (m q κ : ℝ) : ℝ :=
  (renFurstDegreeLoss q*m+renFurstPlateChoice q*m/κ)/(m-1)
def renFurstGap (m s : ℝ) : ℝ := s+1-s*m/(m-1)

/-- For κ=1 the log is not discarded: it is paid by one further ε
using the elementary logarithm inequality. -/
theorem renFurst_log_payment {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) :
    1 + Real.log R ≤ (1+ε⁻¹)*R^ε := by
  have hR0 : 0 < R := by linarith
  have hp : 1 ≤ R^ε := Real.one_le_rpow hR hε.le
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR0 ε)
  rw [Real.log_rpow hR0] at hlog
  have hd : Real.log R ≤ R^ε/ε := (le_div_iff₀ hε).mpr (by linarith)
  calc
    _ ≤ 1+R^ε/ε := by linarith
    _ ≤ R^ε+R^ε/ε := by linarith
    _ = _ := by ring

theorem renFurst_choose_epsilon {m q κ s : ℝ}
    (hm : 2 ≤ m) (hq : 0 ≤ q) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hs : 0 ≤ s) (hs' : s < m-1) :
    ∃ ε > 0, ε < 1/4 ∧
      (m+1)*renFurstPlateChoice q*ε/κ < 1 ∧
      (renFurstTupleLoss m q+renFurstKakeyaLoss m q κ)*ε < renFurstGap m s := by
  have hm' : 0 < m-1 := by linarith
  have hg : 0 < renFurstGap m s := by
    unfold renFurstGap
    rw [sub_pos,div_lt_iff₀ hm']
    nlinarith
  have hA : 0 < renFurstPlateChoice q := by unfold renFurstPlateChoice; positivity
  have hB : 0 < renFurstTupleLoss m q+renFurstKakeyaLoss m q κ := by
    unfold renFurstTupleLoss renFurstKakeyaLoss renFurstBushLoss renFurstDegreeLoss
    positivity
  let ε := min (1/8 : ℝ) (min (κ/(2*((m+1)*renFurstPlateChoice q)))
    (renFurstGap m s/(2*(renFurstTupleLoss m q+renFurstKakeyaLoss m q κ))))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1/8 := min_le_left _ _
  have hε2 : ε ≤ κ/(2*((m+1)*renFurstPlateChoice q)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ renFurstGap m s/(2*(renFurstTupleLoss m q+renFurstKakeyaLoss m q κ)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,by linarith,?_,?_⟩
  · have hp := (le_div_iff₀ (by positivity : 0 < 2*((m+1)*renFurstPlateChoice q))).mp hε2
    apply (div_lt_iff₀ hκ).mpr
    nlinarith
  · have hp := (le_div_iff₀ (by positivity : 0 < 2*(renFurstTupleLoss m q+renFurstKakeyaLoss m q κ))).mp hε3
    nlinarith

/-- Every fixed multiplicative constant is absorbed by the strict final
exponent gap. This is the last numerical contradiction, with no δ-volume
loss in the Kakeya normalization. -/
theorem renFurst_final_contradiction {m q κ s ε c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hεgap : (renFurstTupleLoss m q+renFurstKakeyaLoss m q κ)*ε < renFurstGap m s) :
    ∀ᶠ R : ℝ in atTop, ∀ v : ℝ,
      c*R^(s+1-renFurstTupleLoss m q*ε) ≤ v →
      v ≤ C*R^(s*m/(m-1)+renFurstKakeyaLoss m q κ*ε) → False := by
  let l := s+1-renFurstTupleLoss m q*ε
  let u := s*m/(m-1)+renFurstKakeyaLoss m q κ*ε
  have hgap : 0 < l-u := by
    unfold l u
    unfold renFurstGap at hεgap
    nlinarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hgap).eventually_gt_atTop (C/c)] with R hR hlarge
  intro v hlo hhi
  have hR0 : 0 < R := by linarith
  have hmul := (div_lt_iff₀ hc).mp hlarge
  have hh := mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hR0 u)
  have hpow : R^(l-u)*R^u = R^l := by
    rw [← Real.rpow_add hR0]
    congr 1 <;> ring
  have hstrict : C*R^u < c*R^l := by
    calc
      _ < (R^(l-u)*c)*R^u := hh
      _ = c*(R^(l-u)*R^u) := by ring
      _ = _ := by rw [hpow]
  exact (not_lt_of_ge (hlo.trans hhi)) hstrict

/-- The wedge perturbation ratio is paid by a strictly positive power
of R: δ/ρ relative to the desired ρ^m. -/
theorem renFurst_wedge_slack {m q κ ε C : ℝ}
    (hκ : 0 < κ) (hsmall : (m+1)*renFurstPlateChoice q*ε/κ < 1)
    (hC : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop,
      C*R^(-1+renFurstPlateChoice q*ε/κ) <
        R^(-m*renFurstPlateChoice q*ε/κ)/2 := by
  let a := renFurstPlateChoice q*ε/κ
  have ha : 0 < 1-(m+1)*a := by
    dsimp [a]
    have he : (m+1)*(renFurstPlateChoice q*ε/κ) =
      (m+1)*renFurstPlateChoice q*ε/κ := by ring
    rw [he]
    linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop ha).eventually_gt_atTop (2*C)] with R hR hlarge
  have hR0 : 0 < R := by linarith
  have hh := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos hR0 (-1+a))
  have hpow : R^(1-(m+1)*a)*R^(-1+a) = R^(-m*a) := by
    rw [← Real.rpow_add hR0]
    congr 1 <;> ring
  rw [hpow] at hh
  have h : C*R^(-1+a) < R^(-m*a)/2 := by nlinarith
  convert h using 1 <;> dsimp [a] <;> congr 1 <;> ring

/-- Actual degree cap: the bush loss q is retained twice because
the far threshold is R^(-2ε). -/
theorem renFurst_degree_bound {R s q ε P M CP CM : ℝ}
    (hR : 0 < R) (hCP : 0 ≤ CP) (hCM : 0 ≤ CM)
    (hP : P ≤ CP*R^(s+1+ε))
    (hM : M ≤ CM*P*R^(-1+(1+2*q)*ε)) :
    M ≤ (CM*CP)*R^(s+renFurstDegreeLoss q*ε) := by
  calc
    _ ≤ _ := hM
    _ ≤ CM*(CP*R^(s+1+ε))*R^(-1+(1+2*q)*ε) := by gcongr
    _ = _ := by
      unfold renFurstDegreeLoss
      calc
        _ = (CM*CP)*(R^(s+1+ε)*R^(-1+(1+2*q)*ε)) := by ring
        _ = _ := by rw [← Real.rpow_add hR]; congr 2 <;> ring

/-- Use the original tagged incidence count and the actual maximum
degree to pay the remaining rich base points P₀. -/
theorem renFurst_base_bound {R s q ε T I M P0 cT DM : ℝ}
    (hR : 0 < R) (hcT : 0 < cT) (hDM : 0 < DM) (hP0 : 0 ≤ P0)
    (hT : cT*R^(2*s-ε) ≤ T)
    (hI : T*R^(1-ε) ≤ I)
    (hM : M ≤ DM*R^(s+renFurstDegreeLoss q*ε))
    (hP : I ≤ 4*M*P0) :
    (cT/(4*DM))*R^(s+1-renFurstBushLoss q*ε) ≤ P0 := by
  let d := s+renFurstDegreeLoss q*ε
  let l := s+1-renFurstBushLoss q*ε
  have hd : 0 < R^d := Real.rpow_pos_of_pos hR _
  have hle : cT*R^(2*s+1-2*ε) ≤ 4*(DM*R^d)*P0 := by
    calc
      _ = (cT*R^(2*s-ε))*R^(1-ε) := by
        rw [mul_assoc,← Real.rpow_add hR]; congr 2 <;> ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hT (by positivity)).trans hI
      _ ≤ _ := hP
      _ ≤ _ := by gcongr
  have hpow : R^l*R^d = R^(2*s+1-2*ε) := by
    rw [← Real.rpow_add hR]
    congr 1 <;> unfold l d renFurstBushLoss renFurstDegreeLoss <;> ring
  apply (le_of_mul_le_mul_right ?_ (mul_pos (by positivity : 0 < 4*DM) hd))
  calc
    _ = cT*(R^l*R^d) := by change cT/(4*DM)*R^l*(4*DM*R^d) = _; field_simp; ring
    _ = cT*R^(2*s+1-2*ε) := by rw [hpow]
    _ ≤ _ := hle.trans_eq (by ring)

/-- The far-neighbor union counts the same original P′ edges, not all
potential geometric incidences. Here cB is the fixed bush counting
constant. -/
theorem renFurst_far_union_bound {R s q ε T I P B cT CP cB : ℝ}
    (hR : 0 < R) (hcT : 0 < cT) (hCP : 0 < CP) (hcB : 0 ≤ cB)
    (hB0 : 0 ≤ B)
    (hT : cT*R^(2*s-ε) ≤ T) (hI : T*R^(1-ε) ≤ I)
    (hP : P ≤ CP*R^(s+1+ε))
    (hB : cB*I^2*R^(-2*q*ε) ≤ B*P*T) :
    (cB*cT/CP)*R^(s+1-renFurstBushLoss q*ε) ≤ B := by
  let l := s+1-renFurstBushLoss q*ε
  let p := s+1+ε
  have hT0 : 0 < T := (by positivity : 0 < cT*R^(2*s-ε)).trans_le hT
  have hI2 : (T*R^(1-ε))^2 ≤ I^2 := pow_le_pow_left₀ (by positivity) hI _
  have hx : cB*T^2*R^(2-(2+2*q)*ε) ≤ B*P*T := by
    calc
      _ = cB*(T*R^(1-ε))^2*R^(-2*q*ε) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hR.le]
        norm_num
        rw [show 2-(2+2*q)*ε = (1-ε)*2+(-2*q*ε) by ring,Real.rpow_add hR]
        ring
      _ ≤ _ := (by gcongr : cB*(T*R^(1-ε))^2*R^(-2*q*ε) ≤ cB*I^2*R^(-2*q*ε))
      _ ≤ _ := hB
  have hx' : cB*T*R^(2-(2+2*q)*ε) ≤ B*P := by
    apply le_of_mul_le_mul_right _ hT0
    convert hx using 1 <;> ring
  have hpow : R^(2*s-ε)*R^(2-(2+2*q)*ε) = R^l*R^p := by
    rw [← Real.rpow_add hR,← Real.rpow_add hR]
    congr 1 <;> unfold l p renFurstBushLoss <;> ring
  have hy : cB*cT*(R^l*R^p) ≤ B*(CP*R^p) := by
    rw [← hpow]
    calc
      _ = cB*(cT*R^(2*s-ε))*R^(2-(2+2*q)*ε) := by ring
      _ ≤ cB*T*R^(2-(2+2*q)*ε) := by gcongr
      _ ≤ B*P := hx'
      _ ≤ _ := mul_le_mul_of_nonneg_left hP hB0
  apply le_of_mul_le_mul_right _ (by positivity : 0 < CP*R^p)
  calc
    _ = cB*cT*(R^l*R^p) := by change cB*cT/CP*R^l*(CP*R^p) = _; field_simp; ring
    _ ≤ _ := hy

/-- The plate bound first pays the full 1+log R, including κ=1,
then chooses ρ=R^(-Aε/κ). Its exponent beats the far-neighbor
union by ε exactly. -/
theorem renFurst_plate_small {R s q κ ε P C CP X : ℝ}
    (hR : 1 ≤ R) (hκ : 0 < κ) (hε : 0 < ε)
    (hC : 0 ≤ C) (hCP : 0 ≤ CP)
    (hP : P ≤ CP*R^(s+1+ε))
    (hX : X ≤ C*P*R^(2*ε)*(1+Real.log R)*(R^(-renFurstPlateChoice q*ε/κ))^κ) :
    X ≤ (C*CP*(1+ε⁻¹))*R^(s+1-(renFurstBushLoss q+1)*ε) := by
  have hR0 : 0 < R := by linarith
  have hlog : 0 ≤ 1+Real.log R := by linarith [Real.log_nonneg hR]
  calc
    _ ≤ _ := hX
    _ ≤ C*(CP*R^(s+1+ε))*R^(2*ε)*((1+ε⁻¹)*R^ε)*
        (R^(-renFurstPlateChoice q*ε/κ))^κ := by gcongr; exact renFurst_log_payment hR hε
    _ = _ := by
      rw [←Real.rpow_mul hR0.le]
      have hpow : (-renFurstPlateChoice q*ε/κ)*κ = -renFurstPlateChoice q*ε := by
        field_simp
      rw [hpow]
      calc
        _ = C*CP*(1+ε⁻¹)*(R^(s+1+ε)*R^(2*ε)*R^ε*R^(-renFurstPlateChoice q*ε)) := by ring
        _ = _ := by
          rw [←Real.rpow_add hR0,←Real.rpow_add hR0,←Real.rpow_add hR0]
          congr 2 <;> unfold renFurstBushLoss renFurstPlateChoice <;> ring

theorem renFurst_plate_far_half {s q ε c C : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop,
      C*R^(s+1-(renFurstBushLoss q+1)*ε) ≤
        c*R^(s+1-renFurstBushLoss q*ε)/2 := by
  let l := s+1-renFurstBushLoss q*ε
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2*C/c)] with R hR hbig
  have hR0 : 0 < R := by linarith
  have hmul := (div_le_iff₀ hc).mp hbig
  have hh := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hR0.le (l-ε))
  have hpow : R^ε*R^(l-ε) = R^l := by rw [←Real.rpow_add hR0]; congr 1 <;> ring
  have h' : 2*(C*R^(l-ε)) ≤ c*R^l := by
    calc
      _ ≤ (R^ε*c)*R^(l-ε) := by convert hh using 1 <;> ring
      _ = _ := by rw [show (R^ε*c)*R^(l-ε) = c*(R^ε*R^(l-ε)) by ring,hpow]
  have h : C*R^(l-ε) ≤ c*R^l/2 := by linarith
  convert h using 1 <;> unfold l <;> congr 1 <;> ring

/-- Freeze the tuple of secondary vertices using finite double counting.
The universe is a single finite set of possible tuples, whereas
the allowed tuple fibers may vary with p₀. -/
theorem renFurst_freeze {α β : Type*} [DecidableEq β] (A : Finset α) (V : Finset β)
    (F : α → Finset β) (hV : V.Nonempty)
    (hF : ∀ a∈A, F a ⊆ V) (N : ℕ)
    (hN : ∀ a∈A, N ≤ (F a).card) :
    ∃ b∈V, N*A.card ≤ (A.filter (fun a => b∈F a)).card*V.card := by
  classical
  let c := fun b => (A.filter (fun a => b∈F a)).card
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image V c hV
  refine ⟨b,hb,?_⟩
  have hcount : ∑ a∈A, (F a).card = ∑ b∈V, c b := by
    have hf (a : α) (ha : a∈A) :
        (F a).card = ∑ b∈V, if b∈F a then 1 else 0 := by
      have hEq : V.filter (fun b => b∈F a) = F a := by
        ext b
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨hF a ha h,h⟩⟩
      rw [← Finset.sum_filter, hEq]
      simp
    calc
      _ = ∑ a∈A, ∑ b∈V, if b∈F a then 1 else 0 :=
        Finset.sum_congr rfl hf
      _ = ∑ b∈V, ∑ a∈A, if b∈F a then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b hb
        unfold c
        rw [← Finset.sum_filter]
        simp
  calc
    _ = ∑ _a∈A, N := by simp [Nat.mul_comm]
    _ ≤ ∑ a∈A, (F a).card := Finset.sum_le_sum hN
    _ = _ := hcount
    _ ≤ ∑ _b∈V, c b := Finset.sum_le_sum hmax
    _ = _ := by simp [c,Nat.mul_comm]

/-- Pay the finite averaging cardinal |P|^m against the two rich
bush lower bounds. No exponent has been hidden in pigeonholing. -/
theorem renFurst_tuple_bound {R s q ε P P0 B v CP c0 cB : ℝ} (m : ℕ)
    (hR : 0 < R) (hCP : 0 < CP) (hc0 : 0 ≤ c0) (hcB : 0 ≤ cB)
    (hP0' : 0 ≤ P) (hv : 0 ≤ v)
    (hP : P ≤ CP*R^(s+1+ε))
    (hP0 : c0*R^(s+1-renFurstBushLoss q*ε) ≤ P0)
    (hB : cB*R^(s+1-renFurstBushLoss q*ε) ≤ B)
    (hcount : P0*(B/2)^m ≤ v*P^m) :
    (c0*(cB/2)^m/CP^m)*R^(s+1-renFurstTupleLoss m q*ε) ≤ v := by
  let l := s+1-renFurstBushLoss q*ε
  let p := s+1+ε
  let L := s+1-renFurstTupleLoss m q*ε
  have hB' : (cB/2)*R^l ≤ B/2 := by linarith [hB]
  have hPow : R^l*R^(l*(m:ℝ)) = R^L*R^(p*(m:ℝ)) := by
    rw [←Real.rpow_add hR,←Real.rpow_add hR]
    congr 1 <;> unfold l p L renFurstTupleLoss <;> ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (CP*R^p)^m)
  calc
    _ = (c0*R^l)*(((cB/2)*R^l)^m) := by
      change c0*(cB/2)^m/CP^m*R^L*(CP*R^p)^m = _
      calc
        _ = c0*(cB/2)^m*(R^L*R^(p*(m:ℝ))) := by
          rw [mul_pow, ←Real.rpow_mul_natCast hR.le]
          field_simp <;> ring
        _ = _ := by rw [←hPow,mul_pow,←Real.rpow_mul_natCast hR.le]; ring
    _ ≤ P0*(B/2)^m := by
      have hP00 : 0 ≤ P0 := (by positivity : 0 ≤ c0*R^l).trans hP0
      gcongr
    _ ≤ v*P^m := hcount
    _ ≤ _ := by gcongr

/-- The explicit rescaled Carbery–Valdimarsson premise enters here,
and nowhere in the exponent-selection lemma. The physical cube
δ^d volume has already canceled on both sides. -/
theorem renFurst_kakeya_bound {R s q κ ε m M Δ v DM cΔ C : ℝ}
    (hR : 0 < R) (hm : 2 ≤ m) (hκ : 0 < κ)
    (hDM : 0 < DM) (hcΔ : 0 < cΔ) (hC : 0 ≤ C) (hv : 0 ≤ v)
    (hM0 : 0 ≤ M)
    (hM : M ≤ DM*R^(s+renFurstDegreeLoss q*ε))
    (hΔ : cΔ*R^(-m*renFurstPlateChoice q*ε/κ) ≤ Δ)
    (hKakeya : v*Δ^(1/(m-1)) ≤ C*M^(m/(m-1))) :
    v ≤ (C*DM^(m/(m-1))/cΔ^(1/(m-1)))*
      R^(s*m/(m-1)+renFurstKakeyaLoss m q κ*ε) := by
  let b := 1/(m-1)
  let a := m/(m-1)
  let d := s+renFurstDegreeLoss q*ε
  let w := -m*renFurstPlateChoice q*ε/κ
  let U := s*m/(m-1)+renFurstKakeyaLoss m q κ*ε
  have hm0 : 0 < m-1 := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hΔp : (cΔ*R^w)^b ≤ Δ^b := Real.rpow_le_rpow (by positivity) hΔ hb
  have hMp : M^a ≤ (DM*R^d)^a := Real.rpow_le_rpow hM0 hM ha
  have hK : v*(cΔ*R^w)^b ≤ C*(DM*R^d)^a :=
    (mul_le_mul_of_nonneg_left hΔp hv).trans (hKakeya.trans (mul_le_mul_of_nonneg_left hMp hC))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (cΔ*R^w)^b)
  refine hK.trans_eq ?_
  have he : d*a = U+w*b := by
    unfold d a U w b renFurstKakeyaLoss
    ring
  rw [Real.mul_rpow hDM.le (Real.rpow_nonneg hR.le _), ←Real.rpow_mul hR.le,
    Real.mul_rpow hcΔ.le (Real.rpow_nonneg hR.le _), ←Real.rpow_mul hR.le]
  rw [he,Real.rpow_add hR]
  change C*(DM^a*(R^U*R^(w*b))) = (C*DM^a/cΔ^b)*R^U*(cΔ^b*R^(w*b))
  field_simp <;> ring

/-- Full numerical closure, given the finite bushes, tuple count, geometric
wedge lower bound and the separate Kakeya inequality. A common positive ε
is chosen before R and all cardinal data. In particular k=0 (m=2) is allowed. -/
theorem renFurst_close {q κ s cT CP CM cB cΔ CK : ℝ} (m : ℕ)
    (hm : 2 ≤ m) (hq : 0 ≤ q) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hs : 0 ≤ s) (hs' : s < (m:ℝ)-1)
    (hcT : 0 < cT) (hCP : 0 < CP) (hCM : 0 < CM)
    (hcB : 0 < cB) (hcΔ : 0 < cΔ) (hCK : 0 ≤ CK) :
    ∃ ε > (0:ℝ), ε < 1/4 ∧
      (∀ᶠ R : ℝ in atTop, ∀ T I P M P0 B v Δ : ℝ,
        0 ≤ P → 0 ≤ P0 → 0 ≤ B → 0 ≤ v → 0 ≤ M →
        cT*R^(2*s-ε) ≤ T → T*R^(1-ε) ≤ I →
        P ≤ CP*R^(s+1+ε) →
        M ≤ CM*P*R^(-1+(1+2*q)*ε) →
        I ≤ 4*M*P0 →
        cB*I^2*R^(-2*q*ε) ≤ B*P*T →
        P0*(B/2)^m ≤ v*P^m →
        cΔ*R^(-(m:ℝ)*renFurstPlateChoice q*ε/κ) ≤ Δ →
        v*Δ^(1/((m:ℝ)-1)) ≤ CK*M^((m:ℝ)/((m:ℝ)-1)) →
        False) := by
  have hm' : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  obtain ⟨ε,hε,hε1,hwedge,hgap⟩ := renFurst_choose_epsilon hm' hq hκ hκ1 hs hs'
  let DM := CM*CP
  let b0 := cT/(4*DM)
  let b1 := cB*cT/CP
  let c := b0*(b1/2)^m/CP^m
  let C := CK*DM^((m:ℝ)/((m:ℝ)-1))/cΔ^(1/((m:ℝ)-1))
  have hDM : 0 < DM := by dsimp [DM]; positivity
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hb1 : 0 < b1 := by dsimp [b1]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨ε,hε,hε1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    renFurst_final_contradiction hc hC hgap] with R hR hcontr
  intro T I P M P0 B v Δ hP0 hP00 hB0 hv hM0 hT hI hP hM hbase hbush hcount hw hk
  have hR0 : 0 < R := by linarith
  have hM' := renFurst_degree_bound hR0 hCP.le hCM.le hP hM
  have hbase' := renFurst_base_bound hR0 hcT hDM hP00 hT hI hM' hbase
  have hbush' := renFurst_far_union_bound hR0 hcT hCP hcB.le hB0 hT hI hP hbush
  have hlo := renFurst_tuple_bound m hR0 hCP hb0.le hb1.le hP0 hv hP hbase' hbush' hcount
  have hhi := renFurst_kakeya_bound hR0 hm' hκ hDM hcΔ hCK hv hM0 hM' hw hk
  exact hcontr v hlo hhi

end
end Falconer
