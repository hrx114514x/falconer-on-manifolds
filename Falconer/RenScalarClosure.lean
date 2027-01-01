import Falconer.RenScalarGeometry
import Falconer.RenScalarBudget
import Falconer.RenCoreEntropy
import Falconer.RenThickCover

/-! Ren's approximate scalar arithmetic (Lemma 2.25). All counts are
actual minimal Euclidean closed-ball covering numbers of the same set X.
The proof uses the checked thick translates and discretized core entropy. -/
open Set Finset
open scoped Pointwise
namespace Falconer
noncomputable section

/-- Scalar admissibility uses the same original set, not a subset selected by
the small sum assumption. -/
def renScalarGood {d : ℕ} (δ : ℝ) (X : Set (RenScalarSpace d))
    (K a : ℝ) : Prop :=
  |a| ≤ K ∧ (renBSGBallNum δ (X + a • X):ℝ) ≤ K * renBSGBallNum δ X

theorem renScalarGood_mono {d : ℕ} {δ K L a : ℝ} {X : Set (RenScalarSpace d)}
    (h : K ≤ L) (ha : renScalarGood δ X K a) :
    renScalarGood δ X L a := by
  refine ⟨ha.1.trans h, ha.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem renScalarFiniteCover {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (X : Set (RenScalarSpace d)) (M : ℝ) (hX : ∀ x∈X, ∀ i, |x i| ≤ M) :
    ∃ C : Finset (RenScalarSpace d), renBSGFiniteBallCover δ X C := by
  let A : Set (Fin d → ℝ) := (fun x : RenScalarSpace d => fun i => x i) '' X
  have hA : ∀ x∈A, ∀ i, |x i| ≤ M := by
    rintro _ ⟨x,hx,rfl⟩
    exact hX x hx
  obtain ⟨P,hP⟩ := renBSGAddr_finset hδ A M hA
  obtain ⟨C,_,hC⟩ := renBSGAddr_eucBall_centers hδ X P
    (fun x hx => (hP _).mpr ⟨_, ⟨x,hx,rfl⟩,rfl⟩)
  exact ⟨C,hC⟩

theorem renScalarFiniteSumCover {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (X : Set (RenScalarSpace d)) (M a : ℝ) (hX : ∀ x∈X, ∀ i, |x i| ≤ M) :
    ∃ C : Finset (RenScalarSpace d), renBSGFiniteBallCover δ (X+a • X) C := by
  apply renScalarFiniteCover hδ _ (M+|a| * M)
  rintro z ⟨x,hx,z',⟨y,hy,rfl⟩,rfl⟩ i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  calc
    _ ≤ |x i| + |a*y i| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add (hX x hx i) (mul_le_mul_of_nonneg_left (hX y hy i) (abs_nonneg _))

theorem renScalarGood_approx {d : ℕ} {δ K a M : ℝ} {X : Set (RenScalarSpace d)}
    (hδ : 0 < δ) (hX : X.Nonempty) (hXb : ∀ x∈X, ∀ i, |x i| ≤ M)
    (ha : renScalarGood δ X K a) :
    ∃ T : Finset (RenScalarSpace d), (T.card:ℝ) ≤ K ∧ renScalarApprox δ X a T := by
  obtain ⟨T,_,hcard,hT⟩ := renThick_cover_real_budget hδ.le X (a • X) hX
    (renScalarFiniteCover hδ X M hXb) (renScalarFiniteSumCover hδ X M a hXb) ha.2
  refine ⟨T,hcard,?_⟩
  intro y hy
  obtain ⟨t,ht,u,hu,v,hv,hres⟩ := hT (a • y) (Set.smul_mem_smul_set hy)
  refine ⟨t,ht,u,hu,v,hv,?_⟩
  intro i
  have h := PiLp.norm_apply_le (a • y - (t+(u-v))) i
  simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Real.norm_eq_abs] at h
  rw [show t i + (u i-v i) = t i+u i-v i by ring] at h
  exact h.trans hres

/-- The width may be enlarged before applying the core bound. -/
theorem renScalarCore_mono {d : ℕ} {δ H H' : ℝ} {X A : Set (RenScalarSpace d)}
    {T : Finset (RenScalarSpace d)} (hδ : 0 ≤ δ) (hHH : H ≤ H')
    (h : renScalarCore δ H X A T) : renScalarCore δ H' X A T := by
  intro z hz
  obtain ⟨t,ht,x₁,h₁,x₂,h₂,x₃,h₃,y₁,hy₁,y₂,hy₂,hz'⟩ := h z hz
  exact ⟨t,ht,x₁,h₁,x₂,h₂,x₃,h₃,y₁,hy₁,y₂,hy₂,
    fun i => (hz' i).trans (mul_le_mul_of_nonneg_right hHH hδ)⟩

theorem renScalarCore_pay {d : ℕ} {δ K M : ℝ} {X A : Set (RenScalarSpace d)}
    {T : Finset (RenScalarSpace d)} (hδ : 0 < δ) (hK : 1 ≤ K)
    (hXb : ∀ x∈X, ∀ i, |x i| ≤ M) (hX : X.Nonempty)
    (h1 : renScalarGood δ X K 1) (hcard : (T.card:ℝ) ≤ K^3)
    (hcore : renScalarCore δ (renScalarWidth K) X A T) :
    (renBSGBallNum δ A : ℝ) ≤ renScalarNext d K * renBSGBallNum δ X := by
  have hD : (renBSGBallNum δ (X+X):ℝ) ≤ K * renBSGBallNum δ X := by
    simpa using h1.2
  obtain ⟨C,hC,hCcard⟩ := renCoreEntropy_cover hδ X A M hXb hX K hK hD
    (renScalarWidth K) T hcore
  exact (by exact_mod_cast renBSGBallNum_le δ A C hC : (renBSGBallNum δ A:ℝ) ≤ C.card).trans
    (hCcard.trans (renScalarNext_card_bound hK (by positivity) (by positivity) hcard))

/-- Finite-depth scalar-ring closure with an explicit dimension constant
and exponent 8+d, including both negative and zero scalars. -/
theorem renScalarGood_arithmetic {d : ℕ} {δ K a b M : ℝ} {X : Set (RenScalarSpace d)}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hX : X.Nonempty) (hXb : ∀ x∈X, ∀ i, |x i| ≤ M)
    (h1 : renScalarGood δ X K 1) (ha : renScalarGood δ X K a)
    (hb : renScalarGood δ X K b) :
    renScalarGood δ X (renScalarNext d K) (a+b) ∧
      renScalarGood δ X (renScalarNext d K) (a-b) ∧
      renScalarGood δ X (renScalarNext d K) (a*b) := by
  obtain ⟨Ta,hTa,hea⟩ := renScalarGood_approx hδ hX hXb ha
  obtain ⟨Tb,hTb,heb⟩ := renScalarGood_approx hδ hX hXb hb
  have hwidth : 4 ≤ (renScalarWidth K:ℝ) := by linarith [renScalarWidth_lower (K:=K)]
  have addpay : (renScalarTrans (·+·) Ta Tb).card ≤ Ta.card*Tb.card := renScalarTrans_card ..
  have subpay : (renScalarTrans (·-·) Ta Tb).card ≤ Ta.card*Tb.card := renScalarTrans_card ..
  have mulpay : (renScalarProdTrans a Ta Tb).card ≤ Tb.card * (Ta.card*Ta.card) :=
    renScalarProdTrans_card ..
  have hcard : (Ta.card:ℝ)*(Tb.card:ℝ) ≤ K^3 :=
    renScalarBudget_product hK (by positivity) (by positivity) hTa hTb
  refine ⟨⟨(abs_add_le _ _).trans ((by linarith [ha.1,hb.1] : |a|+|b| ≤ 2*K).trans
    (renScalarNext_ge_double hK)),?_⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact renScalarCore_pay hδ hK hXb hX h1
      ((by exact_mod_cast addpay : ((renScalarTrans (·+·) Ta Tb).card:ℝ) ≤ Ta.card*Tb.card).trans hcard)
      (renScalarCore_mono hδ.le hwidth (renScalarCore_add hea heb))
  · have hs : |a-b| ≤ |a|+|b| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
    exact hs.trans ((by linarith [ha.1,hb.1] : |a|+|b| ≤ 2*K).trans (renScalarNext_ge_double hK))
  · exact renScalarCore_pay hδ hK hXb hX h1
      ((by exact_mod_cast subpay : ((renScalarTrans (·-·) Ta Tb).card:ℝ) ≤ Ta.card*Tb.card).trans hcard)
      (renScalarCore_mono hδ.le hwidth (renScalarCore_sub hea heb))
  · rw [abs_mul]
    exact (mul_le_mul ha.1 hb.1 (abs_nonneg _) (by linarith)).trans
      ((by ring : K*K = K^2).le.trans (renScalarNext_ge_square hK))
  · have hwidth' : 2*|a|+4 ≤ (renScalarWidth K:ℝ) := by linarith [ha.1,renScalarWidth_lower (K:=K)]
    exact renScalarCore_pay hδ hK hXb hX h1
      ((by exact_mod_cast mulpay : ((renScalarProdTrans a Ta Tb).card:ℝ) ≤ Tb.card*(Ta.card*Ta.card)).trans
        (renScalarBudget_triple hK (by positivity) (by positivity) hTa hTb))
      (renScalarCore_mono hδ.le hwidth' (renScalarCore_mul hea heb))

/-- Perturb the coefficient at scale δ/M. The original points remain fixed.
The extra scalar budget condition ensures that coefficient magnitude is paid. -/
theorem renScalarGood_perturb {d : ℕ} {δ K a b M : ℝ} {X : Set (RenScalarSpace d)}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hX : X.Nonempty) (hXb : ∀ x∈X, ∀ i, |x i| ≤ M)
    (h1 : renScalarGood δ X K 1) (ha : renScalarGood δ X K a)
    (hshift : |b-a| * M ≤ δ) (hab : |b-a| ≤ K) :
    renScalarGood δ X (renScalarNext d K) b := by
  obtain ⟨Ta,hTa,hea⟩ := renScalarGood_approx hδ hX hXb ha
  have hwidth : 3 ≤ (renScalarWidth K:ℝ) := by linarith [renScalarWidth_lower (K:=K)]
  have hb : |b| ≤ |a|+|b-a| := by
    calc
      |b| = |a+(b-a)| := congrArg abs (by ring)
      _ ≤ _ := abs_add_le _ _
  refine ⟨hb.trans ((by linarith [ha.1] : |a|+|b-a| ≤ 2*K).trans (renScalarNext_ge_double hK)),?_⟩
  exact renScalarCore_pay hδ hK hXb hX h1
    (hTa.trans (by simpa using (pow_le_pow_right₀ hK (by norm_num : 1 ≤ 3))))
    (renScalarCore_mono hδ.le hwidth (renScalarCore_perturb hXb hδ hshift hea))

/-- Closure under finitely many simultaneous stages of scalar arithmetic. -/
def renScalarGenerated (S : Set ℝ) : ℕ → Set ℝ
  | 0 => S
  | j+1 => renScalarGenerated S j ∪
      {z | ∃ a ∈ renScalarGenerated S j, ∃ b ∈ renScalarGenerated S j,
        z = a+b ∨ z = a-b ∨ z = a*b}

theorem renScalarGood_generated {d : ℕ} {δ K M : ℝ} {X : Set (RenScalarSpace d)}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hX : X.Nonempty) (hXb : ∀ x∈X, ∀ i, |x i| ≤ M)
    (h1 : renScalarGood δ X K 1) (S : Set ℝ)
    (hS : ∀ a∈S, renScalarGood δ X K a) (j : ℕ) :
    ∀ a ∈ renScalarGenerated S j, renScalarGood δ X (renScalarIterBudget d K j) a := by
  have hBase (j : ℕ) : K ≤ renScalarIterBudget d K j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (renScalarIterBudget_step_ge hK j)
  induction j with
  | zero => exact hS
  | succ j ih =>
    intro z hz
    change z ∈ renScalarGenerated S j ∪ _ at hz
    rcases hz with hz | ⟨a,ha,b,hb,hz⟩
    · exact renScalarGood_mono (renScalarIterBudget_step_ge hK j) (ih z hz)
    · have h := renScalarGood_arithmetic hδ (renScalarIterBudget_ge_one hK j) hX hXb
        (renScalarGood_mono (hBase j) h1) (ih a ha) (ih b hb)
      rcases hz with rfl|rfl|rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2

end
end Falconer
