import Falconer.ActualNamedShellGraphParameter
import Falconer.ActualSuffixNamedState
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section

theorem nearShellTransform_cell_bound {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (X : Set E)
    {M K : ℝ} (hM : 0<M) (hK : 0≤K) (hMass : μ.real X≤K*M)
    (Φ : Z×E→ℝ) (b : Z×E→ℂ) (hb : ∀ p, ‖b p‖≤1) (z : Z) :
    ‖nearShellTransform μ X M Φ b z‖≤K := by
  unfold nearShellTransform
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
  have h := norm_integral_le_of_norm_le_const (μ:=μ.restrict X) (C:=1)
    (Filter.Eventually.of_forall fun x => (nearShellIntegrand_norm Φ b (z,x)).trans_le (hb _))
  rw [one_mul,measureReal_restrict_apply_univ] at h
  calc
    _ ≤ M⁻¹*(K*M) := mul_le_mul_of_nonneg_left (h.trans hMass) (inv_nonneg.mpr hM.le)
    _ = K := by field_simp

theorem graphShellRadial_mass_le {R : ℝ} (hR : 0<R) :
    (volume.withDensity (fun r : ℝ => ENNReal.ofReal (graphShellBump (r/R)))) univ
      ≤ ENNReal.ofReal R*ENNReal.ofReal 4 := by
  have h' := shellGraph_radial_rescale hR (fun _ => (1:ℝ≥0∞)) measurable_const
  simp only [mul_one,lintegral_const,one_mul] at h'
  rw [h']
  apply mul_le_mul_left'
  calc
    _ ≤ ∫⁻ t in Ioc (1/4:ℝ) 4, (1:ℝ≥0∞) := lintegral_mono (fun t => by
      simpa using ENNReal.ofReal_le_ofReal (graphShellBump.le_one (x:=t)))
    _ ≤ ENNReal.ofReal 4 := by
      rw [lintegral_const,one_mul,Measure.restrict_apply_univ,Real.volume_Ioc]
      norm_num

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- A terminal angular state has a genuine trivial bound using only
the original cell masses and unit symbols. No stationary phase or
incidence hypothesis is involved. -/
theorem shellNamedH_terminal_bound
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) {M₁ M₂ K₁ K₂ : ℝ}
    (hM₁ : 0<M₁) (hM₂ : 0<M₂) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (hMass₁ : μ.real X≤K₁*M₁) (hMass₂ : ν.real Y≤K₂*M₂)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hb₁ : ∀ z, ‖b₁ z‖≤1) (hb₂ : ∀ z, ‖b₂ z‖≤1)
    (d : ℕ) {P R : ℝ} (hP : 0<P) (hR : 0<R) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R ≤
      ENNReal.ofReal ((R/P)^d)*ENNReal.ofReal 4*
        (((volume : Measure E).toSphere univ)^2*
        (ENNReal.ofReal K₁*ENNReal.ofReal K₂)^2) := by
  let S := (volume : Measure E).toSphere univ
  let C₁ := (ENNReal.ofReal K₁)^2*S
  let C₂ := (ENNReal.ofReal K₂)^2*S
  unfold shellNamedH
  have h₁ (r:ℝ) : (∫⁻ w : sphere (0:E) 1, ‖nearShellTransform μ X M₁
      (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₁ (z.1.2,z.2))
      (fun z : (ℝ×sphere (0:E) 1)×E => b₁ (z.2,z.1.2)) (r,w)‖ₑ^2 ∂(volume : Measure E).toSphere)≤C₁ := by
    have hp (w : sphere (0:E) 1) :
        ‖nearShellTransform μ X M₁
        (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₁ (z.1.2,z.2))
        (fun z : (ℝ×sphere (0:E) 1)×E => b₁ (z.2,z.1.2)) (r,w)‖ₑ≤ENNReal.ofReal K₁ := by
      rw [←ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (nearShellTransform_cell_bound μ X hM₁ hK₁ hMass₁ _ _ (fun z=>hb₁ _) (r,w))
    refine (lintegral_mono (fun w => pow_le_pow_left' (hp w) 2)).trans ?_
    rw [lintegral_const]
  have h₂ (r:ℝ) : (∫⁻ w : sphere (0:E) 1, ‖nearShellTransform ν Y M₂
      (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₂ (z.1.2,z.2))
      (fun z : (ℝ×sphere (0:E) 1)×E => b₂ (z.2,z.1.2)) (r,w)‖ₑ^2 ∂(volume : Measure E).toSphere)≤C₂ := by
    have hp (w : sphere (0:E) 1) :
        ‖nearShellTransform ν Y M₂
        (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₂ (z.1.2,z.2))
        (fun z : (ℝ×sphere (0:E) 1)×E => b₂ (z.2,z.1.2)) (r,w)‖ₑ≤ENNReal.ofReal K₂ := by
      rw [←ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (nearShellTransform_cell_bound ν Y hM₂ hK₂ hMass₂ _ _ (fun z=>hb₂ _) (r,w))
    refine (lintegral_mono (fun w => pow_le_pow_left' (hp w) 2)).trans ?_
    rw [lintegral_const]
  refine (mul_le_mul_left' (lintegral_mono (fun r => mul_le_mul' (h₁ r) (h₂ r))) _).trans ?_
  rw [lintegral_const]
  refine (mul_le_mul_left' (mul_le_mul_left' (graphShellRadial_mass_le hR) (C₁*C₂)) _).trans ?_
  have he : ENNReal.ofReal ((R/P)^d/R)*ENNReal.ofReal R=ENNReal.ofReal ((R/P)^d) := by
    rw [←ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ hR.ne']
  dsimp [C₁,C₂,S]
  rw [mul_pow,pow_two ((volume : Measure E).toSphere univ)]
  calc
    _ = (ENNReal.ofReal ((R/P)^d/R)*ENNReal.ofReal R)*ENNReal.ofReal 4*
      (((volume : Measure E).toSphere univ*(volume : Measure E).toSphere univ)*
        ((ENNReal.ofReal K₁)^2*(ENNReal.ofReal K₂)^2)) := by ac_rfl
    _ = _ := by rw [he]
  all_goals exact le_rfl
/-- A positive collision law on the original product has mass no
larger than the product of its original cell masses, even after
arbitrary measurable testing. -/
theorem original_tested_collision_mass_bound {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (G : Set (X×Y)) (D : X×Y→ℝ) (hD : Measurable D) (S : Set (ℝ×ℝ))
    {M K₁ K₂ : ℝ} (hM : 0<M) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (h₁ : μ.real univ≤K₁*M) (h₂ : ν.real univ≤K₂*M) :
    (M^4)⁻¹ * ((((μ.prod ν).restrict G).map D).prod
      (((μ.prod ν).restrict G).map D) S).toReal ≤ (K₁*K₂)^2 := by
  let law := ((μ.prod ν).restrict G).map D
  have hlaw : law.real univ≤(K₁*M)*(K₂*M) := by
    have hmass : law univ≤(μ.prod ν) univ := by
      dsimp [law]
      rw [Measure.map_apply hD MeasurableSet.univ,preimage_univ]
      exact Measure.restrict_le_self _
    have H := ENNReal.toReal_mono (measure_ne_top (μ.prod ν) univ) hmass
    change law.real univ ≤ (μ.prod ν).real univ at H
    refine H.trans ?_
    rw [←univ_prod_univ,measureReal_prod_prod]
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  haveI : IsFiniteMeasure law := by dsimp [law]; infer_instance
  have hS : ((law.prod law) S).toReal ≤ (law.real univ)^2 := by
    calc
      _ ≤ (law.prod law).real univ := measureReal_mono (subset_univ _)
      _ = _ := by rw [←univ_prod_univ,measureReal_prod_prod,pow_two]
  have hsq := pow_le_pow_left₀ (show 0≤law.real univ from ENNReal.toReal_nonneg) hlaw 2
  calc
    _ ≤ (M^4)⁻¹ * ((K₁*M)*(K₂*M))^2 :=
      mul_le_mul_of_nonneg_left (hS.trans hsq) (by positivity)
    _ = _ := by field_simp; ring

/-- Literal original positive state terminal bound. The two normalized
cell masses and the physical dyadic width are the only factors. -/
theorem suffixNamedD_terminal_bound {d N : ℕ} (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P Q : List (Fin d→Bool))
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w : SuffixParent b o C P × SuffixParent b o C Q → DirectionSphere E)
    (D : E×E→ℝ) (hD : Measurable D) (ρ : Measure E) [IsFiniteMeasure ρ]
    (Cf : ℝ) {M K₁ K₂ : ℝ} (hM : 0<M) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (h₁ : ρ.real (SuffixParent b o C P)≤K₁*M)
    (h₂ : ρ.real (SuffixParent b o C Q)≤K₂*M) :
    suffixNamedD (N:=N) A q a t i b o C P Q F w D ρ Cf M≤(2:ℝ)^(t-a)*(K₁*K₂)^2 := by
  let X := SuffixParent b o C P
  let Y := SuffixParent b o C Q
  let f : X→E := Subtype.val
  let g : Y→E := Subtype.val
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe (suffixPhysicalCube_measurable b o _)
  have hg : MeasurableEmbedding g := MeasurableEmbedding.subtype_coe (suffixPhysicalCube_measurable b o _)
  let μ := ρ.comap f
  let ν := ρ.comap g
  have hμ : μ univ=ρ X := by rw [show μ=ρ.comap f from rfl,hf.comap_apply]; simp [f,X]
  have hν : ν univ=ρ Y := by rw [show ν=ρ.comap g from rfl,hg.comap_apply]; simp [g,Y]
  haveI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact measure_lt_top ρ X⟩
  haveI : IsFiniteMeasure ν := ⟨by rw [hν]; exact measure_lt_top ρ Y⟩
  have hμ' : μ.real univ≤K₁*M := by rw [Measure.real,hμ]; exact h₁
  have hν' : ν.real univ≤K₂*M := by rw [Measure.real,hν]; exact h₂
  let G := actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P N)
    (suffixParentLeaf b o C Q N) w
  let D' : X×Y→ℝ := fun xy=>D (xy.1,xy.2)
  have hD' : Measurable D' := hD.comp ((hf.measurable.comp measurable_fst).prodMk
    (hg.measurable.comp measurable_snd))
  have H := original_tested_collision_mass_bound μ ν G D' hD'
    (TranslatedBinCollision.collision ((2:ℝ)^(-(t:ℝ))) Cf 0) hM hK₁ hK₂ hμ' hν'
  unfold suffixNamedD
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left H (by positivity)

/-- Exact conversion of a terminal width to the global shell loss
exponent. No rounding or asymptotic notation is implicit. -/
theorem terminal_dyadic_width_bound {a v q N d : ℕ} (hN : 0<N)
    (hav : a≤v) (hv : v≤a+100*q) :
    ((2:ℝ)^v/(2:ℝ)^a)^d ≤ ((2:ℝ)^N)^((d:ℝ)*(100*q)/N) := by
  have h : v-a≤100*q := by omega
  have hd : d*(v-a)≤d*(100*q) := Nat.mul_le_mul_left d h
  have he : ((2:ℝ)^v/(2:ℝ)^a)^d=(2:ℝ)^(d*(v-a)) := by
    have H := shellNamedH_dyadic_factor a v d hav
    exact (div_left_inj' (by positivity : (2:ℝ)^v ≠ 0)).mp H
  rw [he]
  calc
    _ ≤ (2:ℝ)^(d*(100*q)) := pow_le_pow_right₀ (by norm_num) hd
    _ = _ := by
      rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
      rw [←Real.rpow_natCast]
      congr 1
      push_cast
      field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']

/-- A bounded terminal geometric factor and two regular-model mass
ratios are paid by a single explicit global power. -/
theorem terminal_angular_numeric_loss {R C K₁ K₂ W ω σ η : ℝ}
    (hR : 1≤R) (hC : 0≤C) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂) (hW : 0≤W)
    (hC' : C≤R^η) (hK₁' : K₁≤R^σ) (hK₂' : K₂≤R^σ) (hW' : W≤R^ω) :
    C*W*(K₁*K₂)^2≤R^(η+ω+4*σ) := by
  have hp : 0<R := by linarith
  calc
    _ ≤ R^η*R^ω*(R^σ*R^σ)^2 := by gcongr
    _ = _ := by
      rw [←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_mul_natCast hp.le]
      norm_num
      rw [←Real.rpow_add hp]
      congr 1
      ring

theorem actual_named_terminal_H_power
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (X Y : Set E) {M₁ M₂ K₁ K₂ : ℝ}
    (hM₁ : 0<M₁) (hM₂ : 0<M₂) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (hMass₁ : μ.real X≤K₁*M₁) (hMass₂ : ν.real Y≤K₂*M₂)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hb₁ : ∀ z, ‖b₁ z‖≤1) (hb₂ : ∀ z, ‖b₂ z‖≤1)
    {a v q N d : ℕ} (hN : 0<N) (hav : a≤v) (hv : v≤a+100*q)
    {σ η : ℝ} (h₁ : K₁≤((2:ℝ)^N)^σ) (h₂ : K₂≤((2:ℝ)^N)^σ)
    (hC : 4*((volume : Measure E).toSphere.real univ)^2≤((2:ℝ)^N)^η) :
    (shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d ((2:ℝ)^a) ((2:ℝ)^v)).toReal
      ≤ ((2:ℝ)^N)^(η+(d:ℝ)*(100*q)/N+4*σ) := by
  have H := shellNamedH_terminal_bound μ ν X Y hM₁ hM₂ hK₁ hK₂ hMass₁ hMass₂
    Φ₁ Φ₂ b₁ b₂ hb₁ hb₂ d (P:=(2:ℝ)^a) (R:=(2:ℝ)^v) (by positivity) (by positivity)
  have hf : ENNReal.ofReal (((2:ℝ)^v/(2:ℝ)^a)^d)*ENNReal.ofReal 4*
        (((volume : Measure E).toSphere univ)^2*
          (ENNReal.ofReal K₁*ENNReal.ofReal K₂)^2)≠∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (measure_ne_top _ _))
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  have HT := ENNReal.toReal_mono hf H
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity : 0≤((2:ℝ)^v/(2:ℝ)^a)^d),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤4),ENNReal.toReal_ofReal hK₁,ENNReal.toReal_ofReal hK₂] at HT
  refine HT.trans ?_
  change (((2:ℝ)^v/(2:ℝ)^a)^d)*4*
      (((volume : Measure E).toSphere.real univ)^2*(K₁*K₂)^2)≤_
  rw [show (((2:ℝ)^v/(2:ℝ)^a)^d)*4*
      (((volume : Measure E).toSphere.real univ)^2*(K₁*K₂)^2)=
      (4*((volume : Measure E).toSphere.real univ)^2)*(((2:ℝ)^v/(2:ℝ)^a)^d)*(K₁*K₂)^2 by ring]
  exact terminal_angular_numeric_loss (by exact one_le_pow₀ (by norm_num)) (by positivity) hK₁ hK₂
    (by positivity) hC h₁ h₂ (terminal_dyadic_width_bound hN hav hv)

theorem actual_named_terminal_D_power {d N : ℕ} (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P Q : List (Fin d→Bool))
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w : SuffixParent b o C P × SuffixParent b o C Q → DirectionSphere E)
    (D : E×E→ℝ) (hD : Measurable D) (ρ : Measure E) [IsFiniteMeasure ρ]
    (Cf : ℝ) {M K₁ K₂ : ℝ} (hM : 0<M) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (h₁ : ρ.real (SuffixParent b o C P)≤K₁*M)
    (h₂ : ρ.real (SuffixParent b o C Q)≤K₂*M)
    (hN : 0<N) (hat : a≤t) (ht : t≤a+100*q)
    {σ : ℝ} (hK₁' : K₁≤((2:ℝ)^N)^σ) (hK₂' : K₂≤((2:ℝ)^N)^σ) :
    suffixNamedD (N:=N) A q a t i b o C P Q F w D ρ Cf M≤
      ((2:ℝ)^N)^((100*q:ℝ)/N+4*σ) := by
  have hw := terminal_dyadic_width_bound (d:=1) hN hat ht
  simp only [pow_one,Nat.cast_one,one_mul] at hw
  have he : (2:ℝ)^t/(2:ℝ)^a=(2:ℝ)^(t-a) := by
    rw [show t=(t-a)+a by omega,pow_add,mul_div_cancel_right₀ _ (by positivity)]
    congr 1
    omega
  rw [he] at hw
  have H := suffixNamedD_terminal_bound (N:=N) A q a t i b o C P Q F w D hD ρ Cf hM hK₁ hK₂ h₁ h₂
  refine H.trans ?_
  have HP := terminal_angular_numeric_loss (R:=(2:ℝ)^N) (C:=1) (η:=0)
    (by exact one_le_pow₀ (by norm_num)) (by norm_num) hK₁ hK₂ (by positivity)
    (by simp) hK₁' hK₂' hw
  simpa only [one_mul,zero_add] using HP

end
end Falconer
