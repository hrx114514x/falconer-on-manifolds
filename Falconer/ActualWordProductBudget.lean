import Falconer.ActualInverseWordExtension
import Falconer.ConjugatedFourierPair
import Falconer.ActualSpatialFourierBudget

/-! Exact ordered Leibniz expansion for each inverse word on the two
angular endpoint symbols. The two derivative orders add to the length
of the original word, rather than using the full order twice. -/
open Set MeasureTheory
open scoped ContDiff BigOperators MeasureTheory
namespace Falconer

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The list retains all multiplicities even when some directions agree. -/
def endpointWordSplits : List I → List (List I × List I)
  | [] => [([], [])]
  | i :: w => (endpointWordSplits w).map (fun p => (i::p.1,p.2)) ++
      (endpointWordSplits w).map (fun p => (p.1,i::p.2))

theorem endpointWordSplits_length (w : List I) : (endpointWordSplits w).length = 2^w.length := by
  induction w with
  | nil => simp [endpointWordSplits]
  | cons i w ih => simp [endpointWordSplits,ih,pow_succ]; omega

theorem endpointWordSplits_order (w : List I) (p : List I × List I)
    (hp : p ∈ endpointWordSplits w) : p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil => simp [endpointWordSplits] at hp; subst p; simp
  | cons i w ih =>
    simp only [endpointWordSplits,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · simp only [List.length_cons]; have := ih q hq; omega
    · simp only [List.length_cons]; have := ih q hq; omega

private theorem contDiff_list_sum (T : List (E → ℂ)) (hT : ∀ g ∈ T, ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y => (T.map (fun g => g y)).sum) := by
  induction T with
  | nil => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E => (0:ℂ)))
  | cons f T ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (hT f (by simp)).add (ih (fun g hg => hT g (by simp [hg])))

/-- A finite list sum of smooth functions can be differentiated once. -/
private theorem fderiv_list_sum (T : List (E → ℂ)) (hT : ∀ g ∈ T, ContDiff ℝ ∞ g)
    (x v : E) :
    fderiv ℝ (fun y => (T.map (fun g => g y)).sum) x v =
      (T.map (fun g => fderiv ℝ g x v)).sum := by
  induction T with
  | nil => simp
  | cons f T ih =>
    have hf := hT f (by simp)
    have ht : ∀ g ∈ T, ContDiff ℝ ∞ g := fun g hg => hT g (by simp [hg])
    have hs := contDiff_list_sum T ht
    simp only [List.map_cons,List.sum_cons]
    rw [fderiv_add (hf.differentiable (by simp) x) (hs.differentiable (by simp) x),
      ContinuousLinearMap.add_apply,ih ht]

private theorem list_sum_splits_add {α : Type*} (T : List α) (f g : α → ℂ) :
    (T.map (fun x => f x + g x)).sum = (T.map f).sum + (T.map g).sum := by
  induction T with
  | nil => simp
  | cons a T ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem directionalWord_endpoint_product (axis : I → E) (w : List I)
    (f g : E → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    directionalWord (fun i _ => axis i) w (fun y => f y * g y) x =
      ((endpointWordSplits w).map (fun p =>
        directionalWord (fun i _ => axis i) p.1 f x *
        directionalWord (fun i _ => axis i) p.2 g x)).sum := by
  induction w generalizing x with
  | nil => simp [directionalWord,endpointWordSplits]
  | cons i w ih =>
    let A := fun k (_ : E) => axis k
    let T := endpointWordSplits w
    let F := fun p : List I × List I => fun y => directionalWord A p.1 f y * directionalWord A p.2 g y
    have hF (p : List I × List I) : ContDiff ℝ ∞ (F p) :=
      (contDiff_directionalWord A (fun _ => contDiff_const) _ f hf).mul
        (contDiff_directionalWord A (fun _ => contDiff_const) _ g hg)
    have hT : ∀ h ∈ T.map F, ContDiff ℝ ∞ h := by
      intro h hh; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hh; exact hF p
    have he : directionalWord A w (fun y => f y * g y) = (fun y => ((T.map F).map (fun h => h y)).sum) := by
      funext y; simpa [T,F,List.map_map,Function.comp_def] using ih y
    change fderiv ℝ (directionalWord A w (fun y => f y * g y)) x (axis i) = _
    rw [he,fderiv_list_sum _ hT]
    simp only [List.map_map,Function.comp_def]
    have hd (p : List I × List I) :
        fderiv ℝ (F p) x (axis i) =
        directionalWord A (i::p.1) f x * directionalWord A p.2 g x +
        directionalWord A p.1 f x * directionalWord A (i::p.2) g x := by
      have hf' := contDiff_directionalWord A (fun _ => contDiff_const) p.1 f hf
      have hg' := contDiff_directionalWord A (fun _ => contDiff_const) p.2 g hg
      dsimp [F]
      rw [fderiv_mul (hf'.differentiable (by simp) x) (hg'.differentiable (by simp) x)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,directionalWord,A]
      ring
    simp_rw [hd]
    rw [list_sum_splits_add]
    simp only [endpointWordSplits,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    rfl

/-- Each term uses just its total order in the uniform jet budget. -/
theorem endpointWord_term_budget (axis : I → E) (haxis : ∀ i, ‖axis i‖ = 1)
    (w : List I) (p : List I × List I) (hp : p ∈ endpointWordSplits w)
    (f g : E → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : E) {A B W : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hfjet : ∀ i ≤ w.length, ‖iteratedFDeriv ℝ i f x‖ ≤ A*W^i)
    (hgjet : ∀ i ≤ w.length, ‖iteratedFDeriv ℝ i g x‖ ≤ B*W^i) :
    ‖directionalWord (fun i _ => axis i) p.1 f x *
      directionalWord (fun i _ => axis i) p.2 g x‖ ≤ A*B*W^w.length := by
  have ho := endpointWordSplits_order w p hp
  have hprod (l : List I) : (l.map (fun k => ‖axis k‖)).prod = 1 := by
    induction l with
    | nil => simp
    | cons i l ih => simp [haxis,ih]
  have hf' := directionalWord_const_jet_le axis hf p.1 0 x
  have hg' := directionalWord_const_jet_le axis hg p.2 0 x
  rw [hprod,one_mul,zero_add] at hf' hg'
  have hf0 : ‖directionalWord (fun i _ => axis i) p.1 f x‖ ≤ A*W^p.1.length := by
    simpa only [norm_iteratedFDeriv_zero] using hf'.trans (hfjet _ (by omega))
  have hg0 : ‖directionalWord (fun i _ => axis i) p.2 g x‖ ≤ B*W^p.2.length := by
    simpa only [norm_iteratedFDeriv_zero] using hg'.trans (hgjet _ (by omega))
  rw [norm_mul,← ho,pow_add]
  calc
    _ ≤ (A*W^p.1.length)*(B*W^p.2.length) :=
      mul_le_mul hf0 hg0 (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem ambientWordApply_endpoint_product (axis : I → E) (S : Finset (FreeMonoid I))
    (q : FreeMonoid I → E → ℂ) (f g : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : E) :
    ambientWordApply axis S q (fun y => f y*g y) x =
      ∑ w ∈ S, q w x * ((endpointWordSplits w.toList).map (fun p =>
        directionalWord (fun i _ => axis i) p.1 f x *
        directionalWord (fun i _ => axis i) p.2 g x)).sum := by
  unfold ambientWordApply
  simp_rw [directionalWord_endpoint_product axis _ f g hf hg]

/-- The multiplicity cost depends only on the fixed word length. -/
private theorem norm_list_sum_le_length {α : Type*} (T : List α)
    (f : α → ℂ) {C : ℝ} (hC : ∀ t ∈ T, ‖f t‖ ≤ C) :
    ‖(T.map f).sum‖ ≤ (T.length:ℝ)*C := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ‖f t‖ + ‖(T.map f).sum‖ := norm_add_le _ _
      _ ≤ C + (T.length:ℝ)*C := add_le_add (hC t (by simp))
        (ih (fun u hu => hC u (by simp [hu])))
      _ = _ := by ring

theorem directionalWord_endpoint_product_budget (axis : I → E) (haxis : ∀ i, ‖axis i‖ = 1)
    (w : List I) (f g : E → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : E) {A B W : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hfjet : ∀ i ≤ w.length, ‖iteratedFDeriv ℝ i f x‖ ≤ A*W^i)
    (hgjet : ∀ i ≤ w.length, ‖iteratedFDeriv ℝ i g x‖ ≤ B*W^i) :
    ‖directionalWord (fun i _ => axis i) w (fun y => f y*g y) x‖ ≤
      (2:ℝ)^w.length*A*B*W^w.length := by
  rw [directionalWord_endpoint_product axis w f g hf hg]
  have H := norm_list_sum_le_length (endpointWordSplits w)
    (fun p => directionalWord (fun i _ => axis i) p.1 f x *
      directionalWord (fun i _ => axis i) p.2 g x)
    (fun p hp => endpointWord_term_budget axis haxis w p hp f g hf hg x hA hB hW hfjet hgjet)
  rw [endpointWordSplits_length,Nat.cast_pow,Nat.cast_ofNat] at H
  exact H.trans_eq (by ring)

/-- At inverse order j there is only one joint angular budget of 2j. -/
theorem ambientWordApply_joint_endpoint_budget (axis : I → E) (haxis : ∀ i, ‖axis i‖ = 1)
    (S : Finset (FreeMonoid I)) (q : FreeMonoid I → E → ℂ)
    (j : ℕ) (horder : ∀ w ∈ S, w.length ≤ 2*j)
    (f g : E → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : E) {A B W : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hfjet : ∀ i ≤ 2*j, ‖iteratedFDeriv ℝ i f x‖ ≤ A*W^i)
    (hgjet : ∀ i ≤ 2*j, ‖iteratedFDeriv ℝ i g x‖ ≤ B*W^i) :
    ‖ambientWordApply axis S q (fun y => f y*g y) x‖ ≤
      (∑ w ∈ S, ‖q w x‖ * (2:ℝ)^w.length)*A*B*W^(2*j) := by
  unfold ambientWordApply
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w hw
  have hj : w.toList.length ≤ 2*j := horder w hw
  rw [norm_mul]
  have H := directionalWord_endpoint_product_budget axis haxis w.toList f g hf hg x hA hB hW
    (fun i hi => hfjet i (hi.trans hj)) (fun i hi => hgjet i (hi.trans hj))
  refine (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans ?_
  have hW' := pow_le_pow_right₀ hW hj
  change ‖q w x‖ * ((2:ℝ)^w.length*A*B*W^w.length) ≤ _
  calc
    _ ≤ ‖q w x‖ * ((2:ℝ)^w.length*A*B*W^(2*j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW' (by positivity)) (norm_nonneg _)
    _ = _ := by ring

/-- Normalize only the derivative scale (never amplitude), retaining
the two independent endpoint profiles, including zero symbols. -/
noncomputable def normalizedEndpointWord (axis : I → E) (w : List I) (f : E → ℂ)
    (W : ℝ) (x : E) : ℂ :=
  directionalWord (fun i _ => axis i) w f x / ((W^w.length:ℝ):ℂ)

theorem normalizedEndpointWord_bound (axis : I → E) (haxis : ∀ i, ‖axis i‖ = 1)
    (w : List I) (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (x : E) {A W : ℝ} (hA : 0 ≤ A) (hW : 1 ≤ W)
    (hjet : ‖iteratedFDeriv ℝ w.length f x‖ ≤ A*W^w.length) :
    ‖normalizedEndpointWord axis w f W x‖ ≤ A := by
  have hp (l : List I) : (l.map (fun k => ‖axis k‖)).prod = 1 := by
    induction l with
    | nil => simp
    | cons i l ih => simp [haxis,ih]
  have H := directionalWord_const_jet_le axis hf w 0 x
  rw [hp,one_mul,zero_add,norm_iteratedFDeriv_zero] at H
  unfold normalizedEndpointWord
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by positivity : 0 < W^w.length)).mpr (H.trans hjet)

theorem normalizedEndpointWord_product (axis : I → E) (w : List I)
    (p : List I × List I) (hp : p ∈ endpointWordSplits w)
    (f g : E → ℂ) (x : E) {W : ℝ} (hW : 0 < W) :
    directionalWord (fun i _ => axis i) p.1 f x *
      directionalWord (fun i _ => axis i) p.2 g x =
      (((W^w.length:ℝ):ℂ)) *
        (normalizedEndpointWord axis p.1 f W x * normalizedEndpointWord axis p.2 g W x) := by
  rw [← endpointWordSplits_order w p hp, pow_add,Complex.ofReal_mul]
  unfold normalizedEndpointWord
  have h1 : (((W^p.1.length:ℝ):ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hW.ne')
  have h2 : (((W^p.2.length:ℝ):ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hW.ne')
  rw [div_mul_div_comm, ← mul_div_assoc, mul_div_cancel_left₀ _ (mul_ne_zero h1 h2)]

/-- Exact ordered product expansion with the full derivative-scale
power extracted before spatial Fourier separation. -/
theorem directionalWord_normalized_endpoint_product (axis : I → E) (w : List I)
    (f g : E → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E)
    {W : ℝ} (hW : 0 < W) :
    directionalWord (fun i _ => axis i) w (fun y => f y*g y) x =
      (((W^w.length:ℝ):ℂ)) * ((endpointWordSplits w).map (fun p =>
        normalizedEndpointWord axis p.1 f W x * normalizedEndpointWord axis p.2 g W x)).sum := by
  rw [directionalWord_endpoint_product axis w f g hf hg]
  let T := endpointWordSplits w
  have hmap : T.map (fun p => directionalWord (fun i _ => axis i) p.1 f x *
      directionalWord (fun i _ => axis i) p.2 g x) =
    T.map (fun p => (((W^w.length:ℝ):ℂ)) *
      (normalizedEndpointWord axis p.1 f W x * normalizedEndpointWord axis p.2 g W x)) :=
    List.map_congr_left (fun p hp => normalizedEndpointWord_product axis w p hp f g x hW)
  change (T.map _).sum = _ * (T.map _).sum
  rw [hmap]
  have H (U : List (List I × List I)) :
      (U.map (fun p => (((W^w.length:ℝ):ℂ)) *
        (normalizedEndpointWord axis p.1 f W x * normalizedEndpointWord axis p.2 g W x))).sum =
      (((W^w.length:ℝ):ℂ)) * (U.map (fun p =>
        normalizedEndpointWord axis p.1 f W x * normalizedEndpointWord axis p.2 g W x)).sum := by
    induction U with
    | nil => simp
    | cons p U ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  exact H T


/-- Actual compact geometric coefficient separation for one normalized
Leibniz term. The angular endpoint functions can depend on spatial
endpoints separately; they are never differentiated spatially. -/
theorem normalizedEndpointWord_spatial_separation
    {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {geom : P → V → ℂ} {K : Set V} (hK : IsCompact K)
    (hgeom : ContDiff ℝ ∞ (Function.uncurry geom))
    (hs : ∀ p x, x ∉ K → geom p x = 0)
    (axis : I → E) (w : List I) (u : List I × List I)
    (hu : u ∈ endpointWordSplits w) (f g : E → ℂ) (z : E) (p : P) (x y : V)
    {W : ℝ} (hW : 0 < W) :
    geom p (x+y) * (directionalWord (fun i _ => axis i) u.1 f z *
      directionalWord (fun i _ => axis i) u.2 g z) =
      (((W^w.length:ℝ):ℂ)) * ∫ ξ : V, separatedCoefficient (geom p) ξ *
        (endpointChar ξ x * normalizedEndpointWord axis u.1 f W z) *
        (endpointChar ξ y * normalizedEndpointWord axis u.2 g W z)
        ∂(separationMeasure : Measure V) := by
  rw [normalizedEndpointWord_product axis w u hu f g z hW,
    (actualSpatialFourier_normalized_family hK hgeom hs).2 p x y]
  have he (ξ : V) : separatedCoefficient (geom p) ξ *
      (endpointChar ξ x * normalizedEndpointWord axis u.1 f W z) *
      (endpointChar ξ y * normalizedEndpointWord axis u.2 g W z) =
      (separatedCoefficient (geom p) ξ * (endpointChar ξ x * endpointChar ξ y)) *
        (normalizedEndpointWord axis u.1 f W z * normalizedEndpointWord axis u.2 g W z) := by ring
  simp_rw [he]
  rw [integral_mul_const]
  ring


/-- The negative-phase factor is the conjugate of the *whole* positive
phase transform, including its spatial Fourier character. -/
theorem endpoint_conjugate_transform
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : MeasureTheory.Measure V)
    (ξ : V) (phase : V → ℂ) (b : V → ℂ) :
    star (∫ y, endpointChar (-ξ) y * (star (phase y) * star (b y)) ∂μ) =
      ∫ y, endpointChar ξ y * (phase y * b y) ∂μ := by
  change (starRingEnd ℂ) _ = _
  rw [← integral_conj]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with y
  simp only [map_mul,starRingEnd_apply,star_star,conj_endpointChar_neg]


end Falconer
