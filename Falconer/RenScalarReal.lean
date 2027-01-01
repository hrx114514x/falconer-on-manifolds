import Falconer.RenScalarClosure
import Falconer.RenScalarPerturb

/-! One-dimensional specialization: actual closed-ball counts on the
real line, invariant under the genuine one-coordinate Euclidean isometry. -/
open Set Finset
open scoped Pointwise
namespace Falconer
noncomputable section

theorem renScalarBallNum_equiv {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (e : E ≃ F) (he : ∀ x y, dist (e x) (e y) = dist x y) (δ : ℝ) (X : Set E) :
    renBSGBallNum δ (e '' X) = renBSGBallNum δ X := by
  classical
  unfold renBSGBallNum
  congr 1
  ext n
  constructor
  · rintro ⟨C,hC,hcard⟩
    refine ⟨C.map e.symm.toEmbedding,?_,by simpa using hcard⟩
    intro x hx
    obtain ⟨c,hc,hd⟩ := hC (e x) ⟨x,hx,rfl⟩
    refine ⟨e.symm c,Finset.mem_map.mpr ⟨c,hc,rfl⟩,?_⟩
    rw [← he x (e.symm c), e.apply_symm_apply]
    exact hd
  · rintro ⟨C,hC,hcard⟩
    refine ⟨C.map e.toEmbedding,?_,by simpa using hcard⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,hc,hd⟩ := hC x hx
    exact ⟨e c,Finset.mem_map.mpr ⟨c,hc,rfl⟩,by rw [he]; exact hd⟩

def renScalarRealEquiv : ℝ ≃ RenScalarSpace 1 where
  toFun x := EuclideanSpace.single 0 x
  invFun y := y 0
  left_inv x := by simp
  right_inv y := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp

theorem renScalarRealEquiv_apply (x : ℝ) (i : Fin 1) :
    renScalarRealEquiv x i = x := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [renScalarRealEquiv]

theorem renScalarRealEquiv_add (x y : ℝ) :
    renScalarRealEquiv (x+y) = renScalarRealEquiv x + renScalarRealEquiv y := by
  ext i
  simp only [PiLp.add_apply,renScalarRealEquiv_apply]

theorem renScalarRealEquiv_sub (x y : ℝ) :
    renScalarRealEquiv (x-y) = renScalarRealEquiv x - renScalarRealEquiv y := by
  ext i
  simp only [PiLp.sub_apply,renScalarRealEquiv_apply]

theorem renScalarRealEquiv_smul (a x : ℝ) :
    renScalarRealEquiv (a*x) = a • renScalarRealEquiv x := by
  ext i
  simp only [PiLp.smul_apply,smul_eq_mul,renScalarRealEquiv_apply]

theorem renScalarRealEquiv_dist (x y : ℝ) :
    dist (renScalarRealEquiv x) (renScalarRealEquiv y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← renScalarRealEquiv_sub]
  change ‖EuclideanSpace.single (0:Fin 1) (x-y)‖ = _
  simp

theorem renScalarRealBallNum (δ : ℝ) (X : Set ℝ) :
    renBSGBallNum δ (renScalarRealEquiv '' X) = renBSGBallNum δ X :=
  renScalarBallNum_equiv renScalarRealEquiv renScalarRealEquiv_dist δ X

theorem renScalarRealEquiv_image_sum (X : Set ℝ) (a : ℝ) :
    renScalarRealEquiv '' (X+a • X) =
      (renScalarRealEquiv '' X) + a • (renScalarRealEquiv '' X) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    change renScalarRealEquiv (x+a*y) ∈ _
    rw [renScalarRealEquiv_add,renScalarRealEquiv_smul]
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    refine ⟨x+a*y,⟨x,hx,a*y,⟨y,hy,rfl⟩,rfl⟩,?_⟩
    rw [renScalarRealEquiv_add,renScalarRealEquiv_smul]

def renScalarRealGood (δ : ℝ) (X : Set ℝ) (K a : ℝ) : Prop :=
  |a| ≤ K ∧ (renBSGBallNum δ (X+a • X):ℝ) ≤ K * renBSGBallNum δ X

theorem renScalarRealGood_iff (δ : ℝ) (X : Set ℝ) (K a : ℝ) :
    renScalarRealGood δ X K a ↔ renScalarGood δ (renScalarRealEquiv '' X) K a := by
  unfold renScalarRealGood renScalarGood
  rw [← renScalarRealEquiv_image_sum,renScalarRealBallNum,renScalarRealBallNum]

theorem renScalarRealGood_arithmetic {δ K a b M : ℝ} {X : Set ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hX : X.Nonempty) (hXb : ∀ x∈X, |x| ≤ M)
    (h1 : renScalarRealGood δ X K 1) (ha : renScalarRealGood δ X K a)
    (hb : renScalarRealGood δ X K b) :
    renScalarRealGood δ X (renScalarNext 1 K) (a+b) ∧
      renScalarRealGood δ X (renScalarNext 1 K) (a-b) ∧
      renScalarRealGood δ X (renScalarNext 1 K) (a*b) := by
  simp only [renScalarRealGood_iff] at *
  apply renScalarGood_arithmetic hδ hK (hX.image _)
    (X := renScalarRealEquiv '' X) (M:=M) ?_ h1 ha hb
  rintro _ ⟨x,hx,rfl⟩ i
  simpa [renScalarRealEquiv_apply] using hXb x hx

theorem renScalarRealGood_perturb {δ K a b M : ℝ} {X : Set ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hX : X.Nonempty) (hXb : ∀ x∈X, |x| ≤ M)
    (h1 : renScalarRealGood δ X K 1) (ha : renScalarRealGood δ X K a)
    (hshift : |b-a| * M ≤ δ) (hab : |b-a| ≤ K) :
    renScalarRealGood δ X (renScalarNext 1 K) b := by
  simp only [renScalarRealGood_iff] at *
  apply renScalarGood_perturb hδ hK (hX.image _) (X:=renScalarRealEquiv '' X) (M:=M)
    ?_ h1 ha hshift hab
  rintro _ ⟨x,hx,rfl⟩ i
  simpa [renScalarRealEquiv_apply] using hXb x hx

/-- The first part of Ren's Lemma 2.25, at the natural power budget:
if |x| ≤ K and |a-b| ≤ δK, then the real scalar sum bound costs
only a constant times K³. No small doubling assumption is needed. -/
theorem renScalarRealGood_perturb_budget {δ K a b : ℝ} {X : Set ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 1 ≤ K)
    (hXb : ∀ x∈X, |x| ≤ K) (ha : renScalarRealGood δ X K a)
    (hshift : |b-a| ≤ δ*K) :
    renScalarRealGood δ X (26*K^3) b := by
  let E := renScalarRealEquiv '' X
  have hE : ∀ x∈E, ∀ i, |x i| ≤ K := by
    rintro _ ⟨x,hx,rfl⟩ i
    simpa [renScalarRealEquiv_apply] using hXb x hx
  let H : ℕ := ⌈K^2⌉₊
  have hH : K^2 ≤ (H:ℝ) := Nat.le_ceil _
  have hH' : (H:ℝ) ≤ K^2+1 := (Nat.ceil_lt_add_one (sq_nonneg K)).le
  have hK0 : 0 ≤ K := by linarith
  have hperturb : |b-a| * K ≤ (H:ℝ)*δ := by
    calc
      _ ≤ (δ*K)*K := mul_le_mul_of_nonneg_right hshift hK0
      _ = K^2*δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hH hδ.le
  have he := renScalarPerturb_coeff hδ E K hE a b H hperturb
    (renScalarFiniteSumCover hδ E K a hE)
  have hb : |b| ≤ |a|+|b-a| := by
    calc
      |b| = |a+(b-a)| := congrArg abs (by ring)
      _ ≤ _ := abs_add_le _ _
  have hshift' : |b-a| ≤ K := hshift.trans (by nlinarith)
  have hpow : K ≤ K^3 := by simpa using (pow_le_pow_right₀ hK (by norm_num : 1 ≤ 3))
  refine ⟨hb.trans ((by linarith [ha.1] : |a|+|b-a| ≤ 2*K).trans (by linarith)),?_⟩
  have hE' : (renBSGBallNum δ (E+a • E):ℝ) ≤ K * renBSGBallNum δ E :=
    ((renScalarRealGood_iff ..).mp ha).2
  have he' : (renBSGBallNum δ (E+b • E):ℝ) ≤
      renBSGBallNum δ (E+a • E) * (2*((H:ℝ)+1)+7) * 2 := by
    norm_num at he ⊢
    exact_mod_cast he
  have hfactor : 2*((H:ℝ)+1)+7 ≤ 13*K^2 := by
    have hsq : 1 ≤ K^2 := one_le_pow₀ hK
    linarith
  have hbound : (renBSGBallNum δ (E+b • E):ℝ) ≤ 26*K^3 * renBSGBallNum δ E := by
    calc
      _ ≤ _ := he'
      _ ≤ (K*renBSGBallNum δ E) * (13*K^2) * 2 := by gcongr
      _ = _ := by ring
  exact ((renScalarRealGood_iff ..).mpr ⟨show |b| ≤ 26*K^3 from
    hb.trans ((by linarith [ha.1] : |a|+|b-a| ≤ 2*K).trans (by linarith)), hbound⟩).2

theorem renScalarRealGood_generated {δ K M : ℝ} {X : Set ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hX : X.Nonempty) (hXb : ∀ x∈X, |x| ≤ M)
    (h1 : renScalarRealGood δ X K 1) (S : Set ℝ)
    (hS : ∀ a∈S, renScalarRealGood δ X K a) (j : ℕ) :
    ∀ a ∈ renScalarGenerated S j, renScalarRealGood δ X (renScalarIterBudget 1 K j) a := by
  intro a ha
  apply (renScalarRealGood_iff ..).mpr
  apply renScalarGood_generated hδ hK (hX.image _) (X:=renScalarRealEquiv '' X) (M:=M)
    ?_ ((renScalarRealGood_iff ..).mp h1) S ?_ j a ha
  · rintro _ ⟨x,hx,rfl⟩ i
    simpa [renScalarRealEquiv_apply] using hXb x hx
  · intro s hs
    exact (renScalarRealGood_iff ..).mp (hS s hs)

theorem renScalarRealGood_zero {δ K : ℝ} {X : Set ℝ}
    (hX : X.Nonempty) (hK : 1 ≤ K) :
    renScalarRealGood δ X K 0 := by
  have hsum : X + (0:ℝ) • X = X := by
    ext z
    constructor
    · rintro ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
      simpa using hx
    · intro hz
      obtain ⟨y,hy⟩ := hX
      exact ⟨z,hz,0,⟨y,hy,zero_smul ℝ y⟩,by simp⟩
  refine ⟨by simp; linarith,?_⟩
  rw [hsum]
  simpa using mul_le_mul_of_nonneg_right hK (show 0 ≤ (renBSGBallNum δ X:ℝ) by positivity)

/-- He-growth uses one multiplication/addition by a signed seed per stage.
Our indexing starts at zero, corresponding to He’s ⟨S⟩₁. -/
def renScalarHeSeed (S : Set ℝ) : Set ℝ :=
  S ∪ {z | ∃ a∈S, z = -a}

def renScalarHeGenerated (S : Set ℝ) : ℕ → Set ℝ
  | 0 => renScalarHeSeed S
  | j+1 => renScalarHeGenerated S j ∪
      {z | ∃ a∈renScalarHeGenerated S j, ∃ b∈renScalarHeSeed S,
        z = a+b ∨ z = a*b}

theorem renScalarHeSeed_subset (S : Set ℝ) (j : ℕ) :
    renScalarHeSeed S ⊆ renScalarGenerated (S ∪ {0}) (j+1) := by
  induction j with
  | zero =>
    intro z hz
    change z ∈ S ∪ _ at hz
    change z ∈ (S ∪ {0}) ∪ _
    rcases hz with hz | ⟨a,ha,rfl⟩
    · exact Or.inl (Or.inl hz)
    · exact Or.inr ⟨0,Or.inr (by simp),a,Or.inl ha,Or.inr (Or.inl (by simp))⟩
  | succ j ih =>
    intro z hz
    exact Or.inl (ih hz)

theorem renScalarHeGenerated_subset (S : Set ℝ) (j : ℕ) :
    renScalarHeGenerated S j ⊆ renScalarGenerated (S ∪ {0}) (j+1) := by
  induction j with
  | zero => exact renScalarHeSeed_subset S 0
  | succ j ih =>
    intro z hz
    change z ∈ renScalarHeGenerated S j ∪ _ at hz
    change z ∈ renScalarGenerated (S ∪ {0}) (j+1) ∪ _
    rcases hz with hz | ⟨a,ha,b,hb,hz⟩
    · exact Or.inl (ih hz)
    · exact Or.inr ⟨a,ih ha,b,renScalarHeSeed_subset S j hb,hz.imp id Or.inr⟩

theorem renScalarRealGood_heGenerated {δ K M : ℝ} {X : Set ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hX : X.Nonempty) (hXb : ∀ x∈X, |x| ≤ M)
    (h1 : renScalarRealGood δ X K 1) (S : Set ℝ)
    (hS : ∀ a∈S, renScalarRealGood δ X K a) (j : ℕ) :
    ∀ a ∈ renScalarHeGenerated S j,
      renScalarRealGood δ X (renScalarIterBudget 1 K (j+1)) a := by
  intro a ha
  have hS' : ∀ a ∈ S ∪ ({0}:Set ℝ), renScalarRealGood δ X K a := by
    intro b hb
    rcases hb with hb | hb
    · exact hS b hb
    · have : b = 0 := Set.mem_singleton_iff.mp hb
      subst b
      exact renScalarRealGood_zero hX hK
  exact renScalarRealGood_generated hδ hK hX hXb h1 _ hS' (j+1) _ (renScalarHeGenerated_subset S j ha)

theorem renScalarRealGood_mono {δ K L a : ℝ} {X : Set ℝ}
    (h : K ≤ L) (ha : renScalarRealGood δ X K a) :
    renScalarRealGood δ X L a := by
  exact ⟨ha.1.trans h,ha.2.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

/-- Conditional on the actual near-cover produced by He’s growth theorem,
every coefficient of that interval, and its translate by 1, has small
original scalar sum. Only this near-cover, not the small sums, is required
as an additional input. -/
theorem renScalarRealGood_heNear {δ K : ℝ} {X : Set ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hK : 1 ≤ K) (hX : X.Nonempty)
    (hXb : ∀ x∈X, |x| ≤ K)
    (h1 : renScalarRealGood δ X K 1) (S B : Set ℝ)
    (hS : ∀ a∈S, renScalarRealGood δ X K a) (j : ℕ)
    (hnear : ∀ w∈B, ∃ a∈renScalarHeGenerated S j, |w-a| ≤ δ) :
    let L := renScalarIterBudget 1 K (j+1)
    ∀ w∈B, renScalarRealGood δ X (26*L^3) w ∧
      renScalarRealGood δ X (renScalarNext 1 (26*L^3)) (1+w) := by
  let L := renScalarIterBudget 1 K (j+1)
  have hL : 1 ≤ L := renScalarIterBudget_ge_one hK _
  have hKL (n : ℕ) : K ≤ renScalarIterBudget 1 K n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (renScalarIterBudget_step_ge hK n)
  have hK' : K ≤ L := hKL _
  have hLpow : L ≤ L^3 := by simpa using (pow_le_pow_right₀ hL (by norm_num : 1 ≤ 3))
  have hL' : L ≤ 26*L^3 := by linarith
  have h1L : renScalarRealGood δ X (26*L^3) 1 := renScalarRealGood_mono (hK'.trans hL') h1
  change ∀ w∈B, renScalarRealGood δ X (26*L^3) w ∧ renScalarRealGood δ X (renScalarNext 1 (26*L^3)) (1+w)
  intro w hw
  obtain ⟨a,ha,hwδ⟩ := hnear w hw
  have ha' : renScalarRealGood δ X L a :=
    renScalarRealGood_heGenerated hδ hK hX hXb h1 S hS j a ha
  have hwδ' : |w-a| ≤ δ*L := by nlinarith
  have hw' := renScalarRealGood_perturb_budget hδ hδ1 hL
    (fun x hx => (hXb x hx).trans hK') ha' hwδ'
  exact ⟨hw', (renScalarRealGood_arithmetic hδ (hL.trans hL') hX hXb h1L h1L hw').1⟩

/-- The singleton case involves exactly one ball; signs and zero need no
nonzero or distinct scalar assumptions. -/
theorem renScalarBallNum_singleton {E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    (hδ : 0 ≤ δ) (x : E) : renBSGBallNum δ ({x}:Set E) = 1 := by
  classical
  have hc : renBSGFiniteBallCover δ ({x}:Set E) {x} := by
    rintro y hy
    have hy' : y=x := Set.mem_singleton_iff.mp hy
    subst y
    exact ⟨x,by simp,by simpa using hδ⟩
  have hu := renBSGBallNum_le δ ({x}:Set E) ({x}:Finset E) hc
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ ({x}:Set E) ⟨{x},hc⟩
  obtain ⟨c,hc',_⟩ := hC x (by simp)
  have hl : 0 < renBSGBallNum δ ({x}:Set E) := by
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨c,hc'⟩
  exact Nat.le_antisymm (by simpa using hu) (by omega)

theorem renScalarRealGood_singleton {δ K a x : ℝ} (hδ : 0 ≤ δ) (hK : 1 ≤ K)
    (ha : |a| ≤ K) : renScalarRealGood δ ({x}:Set ℝ) K a := by
  refine ⟨ha,?_⟩
  have hsum : ({x}:Set ℝ) + a • ({x}:Set ℝ) = {x+a*x} := by
    simp [smul_eq_mul]
  rw [hsum,renScalarBallNum_singleton hδ,renScalarBallNum_singleton hδ]
  simpa using hK

theorem renScalarRealGood_singleton_zero_negative {δ x : ℝ} (hδ : 0 ≤ δ) :
    renScalarRealGood δ ({x}:Set ℝ) 1 0 ∧ renScalarRealGood δ ({x}:Set ℝ) 1 (-1) := by
  exact ⟨renScalarRealGood_singleton hδ le_rfl (by norm_num),
    renScalarRealGood_singleton hδ le_rfl (by norm_num)⟩

end
end Falconer
