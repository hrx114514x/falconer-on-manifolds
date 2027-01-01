import Falconer.ActualGraphFourCompleteRejection
import Falconer.ActualGraphNormalizedRawMass
import Falconer.ActualGraphShellEnergyBridge
import Falconer.ActualRetainedMaskedEnergy

set_option maxHeartbeats 1400000
open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

theorem actualGraph_normalized_child_edge_factor {S : Set E}
    (ψ : ℝ × (E × E) → ℝ) (e R : ℝ) (α : Measure (ActualGraphAngles E))
    (μ₁ μ₂ ν₁ ν₂ : Measure S) (w : ActualGraphAngles E→ℝ)
    (b₁ b₂ c₁ c₂ : DirectionSphere E→S→ℂ) {m : ℝ} (hm : 0 < m) :
    ‖∫ p, (w p.1:ℂ) *
      ((actualGraphChild ψ e R μ₁ μ₂ b₁ b₂ p/(m:ℂ))*
        conj (actualGraphChild ψ e R ν₁ ν₂ c₁ c₂ p/(m:ℂ))) ∂actualGraphParameterMeasure α‖ =
    ‖actualGraphFourTransforms ψ e R α μ₁ μ₂ ν₁ ν₂ (fun q=>(w q:ℂ)) b₁ b₂ c₁ c₂‖/m^2 := by
  rw [actualGraphFourTransforms_eq_graph_edge]
  have h : (fun p : ActualGraphAngles E × ℝ => (w p.1:ℂ) *
      ((actualGraphChild ψ e R μ₁ μ₂ b₁ b₂ p/(m:ℂ))*
        conj (actualGraphChild ψ e R ν₁ ν₂ c₁ c₂ p/(m:ℂ)))) =
      fun p => ((w p.1:ℂ)*(actualGraphChild ψ e R μ₁ μ₂ b₁ b₂ p*
        conj (actualGraphChild ψ e R ν₁ ν₂ c₁ c₂ p)))/(m:ℂ)^2 := by
    funext p
    simp only [map_div₀,Complex.conj_ofReal]
    ring
  rw [h,integral_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]

/-- The actual normalized parent energy in the positive shell measure.
The labels, masks, and original restricted spatial cells are identified
with the actual retained grid. Rejected edge estimates are proved by
the actual three center routes, not supplied as independent estimates.
The child maximum remains the explicit induction hypothesis. -/
theorem actualB_normalized_shell_energy {ι : Type*} [Fintype ι]
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hflat : ∀ p : E × E, (0,p) ∈ U → ψ (0,p)=⟪p.2,radialNormalize p.1⟫_ℝ)
    (B₀ : OrthonormalBasis ι ℝ (RemoteAxisSpace n))
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S) (hcI : Convex ℝ I) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ w : E, ‖w‖=1 → ∀ x ∈ S, (e,(w,x)) ∈ U)
    (hinv : ∀ e p w z, (e,(p,z)) ∈ U → (e,(w,z)) ∈ U →
      radialNormalize p=radialNormalize w → ψ (e,(p,z))=ψ (e,(w,z)))
    {r : ℝ} (hr : 0 < r) (hcollar : Icc (-r) r ×ˢ (sphere (0:E) 1 ×ˢ S)⊆U)
    (J : ℕ) :
    ∃ M ≥ (0:ℝ), ∃ ε>0, ∃ C ≥ 0, ∀ e ∈ I, 0 < e → |e|<ε →
      ∀ {L D κ : Type} [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
      {d₁ d₂ : ℕ} (caps : Finset κ) (s₁ : Finset L) (s₂ : Finset D)
      (A : κ→ActualRetainedMaskedGrid ψ e S L S d₁)
      (B : κ→ActualRetainedMaskedGrid ψ e S D S d₂)
      (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      [IsFiniteMeasure ((volume : Measure E).toSphere)]
      (a : L→Set S) (b : D→Set S) (P Q : Set S),
      Set.PairwiseDisjoint (↑s₁) a → Set.PairwiseDisjoint (↑s₂) b →
      (∀ i ∈ s₁,MeasurableSet (a i)) → (∀ i ∈ s₂,MeasurableSet (b i)) →
      (∀ i ∈ s₁,a i⊆P) → (∀ i ∈ s₂,b i⊆Q) →
      0 < μ.real P → 0 < ν.real Q →
      ∀ (β₁ β₂ : κ→E→ℝ) (f : L→E→S→ℂ) (g : D→E→S→ℂ),
      (∀ c ∈ caps, (A c).μ=(volume : Measure E).toSphere ∧ (B c).μ=(volume : Measure E).toSphere ∧
        (∀ i,(A c).ν i=μ.restrict (a i)) ∧ (∀ i,(B c).ν i=ν.restrict (b i)) ∧
        (∀ q,(A c).weight q=β₁ c q) ∧ (∀ q,(B c).weight q=β₂ c q) ∧
        (∀ i q x,retainedMaskedSymbol (A c).F (A c).n (A c).capCenter (A c).symbol i q x=f i q x) ∧
        (∀ i q x,retainedMaskedSymbol (B c).F (B c).n (B c).capCenter (B c).symbol i q x=g i q x)) →
      (∀ c ∈ caps,ContDiff ℝ ∞ (β₁ c) ∧ ContDiff ℝ ∞ (β₂ c)) →
      (∀ c ∈ caps,∀ q:DirectionSphere E, 0 ≤ β₁ c q ∧ β₁ c q ≤ 1 ∧ 0 ≤ β₂ c q ∧ β₂ c q ≤ 1) →
      (∀ q:ActualGraphAngles E,∑ c ∈ caps,β₁ c q.1*β₂ c q.2=1) →
      (∀ i, Measurable (fun z:DirectionSphere E × S=>f i z.1 z.2)) →
      (∀ i, Measurable (fun z:DirectionSphere E × S=>g i z.1 z.2)) →
      (∀ i q x, ‖f i (q:DirectionSphere E) x‖ ≤ 1) → (∀ i q x, ‖g i (q:DirectionSphere E) x‖ ≤ 1) →
      (∀ i x, ContDiff ℝ ∞ (fun w=>f i w x)) → (∀ i x, ContDiff ℝ ∞ (fun w=>g i w x)) →
      ∀ (T₁ T₂ : κ→RemoteAxisSpace n→ₗᵢ[ℝ] E),
      Module.finrank ℝ E=Module.finrank ℝ (RemoteAxisSpace n)+1 →
      (∀ c ∈ caps,∀ v,⟪((A c).capCenter:E),T₁ c v⟫_ℝ=0) →
      (∀ c ∈ caps,∀ v,⟪((B c).capCenter:E),T₂ c v⟫_ℝ=0) →
      (∀ c ∈ caps,∀ v:E,⟪v,((A c).capCenter:E)⟫_ℝ=0 → ∃ z,T₁ c z=v) →
      (∀ c ∈ caps,∀ v:E,⟪v,((B c).capCenter:E)⟫_ℝ=0 → ∃ z,T₂ c z=v) →
      ∀ (τ s d δ W Freq R σ X Y Lscale aperture Aw : ℝ) (k₁ k₂ : κ→ℕ),
      0 < τ → 0 ≤ s → 0 ≤ d → 0 < δ → δ ≤ 1 → 1 ≤ W → 0 < Freq → 1 ≤ R → 0 ≤ σ →
      0 < Y → 0 < aperture → 0 ≤ Lscale → 1 ≤ Aw →
      (R^σ)^10 ≤ X → Y ≤ X*(R^σ)^2 → Lscale ≤ X*(R^σ)^2 →
      Freq*τ=X*(R^σ)^30 →
      W ≤ Aw*(1+rejectionSymbolBudget (R^σ) Lscale+(rejectionCapRadius (R^σ) Y aperture)⁻¹+Y/(R^σ)^30) →
      M*(4*s+d*δ+d*δ) ≤ τ/2 → M*(2*s+d*δ) ≤ τ/(2*((Fintype.card ι:ℝ)+1)) →
      2*s+d ≤ W*τ →
      (∀ c ∈ caps, ∀ i j:L, ‖e • (A c).point i-e • (A c).point j‖ ≤ d) →
      (∀ c ∈ caps, ∀ i j:D, ‖e • (B c).point i-e • (B c).point j‖ ≤ d) →
      (∀ c ∈ caps,∀ i ∈ s₁,∀ x ∈ a i,‖e • (x:E)-e • (A c).point i‖ ≤ s) →
      (∀ c ∈ caps,∀ i ∈ s₂,∀ x ∈ b i,‖e • (x:E)-e • (B c).point i‖ ≤ s) →
      (∀ c ∈ caps,∀ x:E,δ/4 ≤ dist x ((A c).capCenter:E)→β₁ c x=0) →
      (∀ c ∈ caps,∀ x:E,δ/4 ≤ dist x ((B c).capCenter:E)→β₂ c x=0) →
      (∀ c ∈ caps,∀ w ∈ sphere (0:E) 1,∀ j ≤ J,
        ‖iteratedFDeriv ℝ j (fun θ=>(β₁ c θ:ℂ)) w‖ ≤ W^j ∧
        ‖iteratedFDeriv ℝ j (fun θ=>(β₂ c θ:ℂ)) w‖ ≤ W^j) →
      (∀ i x,∀ w ∈ sphere (0:E) 1,∀ j ≤ J,‖iteratedFDeriv ℝ j (fun θ=>f i θ x) w‖ ≤ W^j) →
      (∀ i x,∀ w ∈ sphere (0:E) 1,∀ j ≤ J,‖iteratedFDeriv ℝ j (fun θ=>g i θ x) w‖ ≤ W^j) →
      (∀ c ∈ caps,τ+τ+M*(A c).spatialRadius*(A c).capRadius ≤ (A c).width) →
      (∀ c ∈ caps,τ+τ+M*(B c).spatialRadius*(B c).capRadius ≤ (B c).width) →
      (∀ c ∈ caps,(A c).spacing⁻¹*(4*(2*τ)) ≤ (k₁ c:ℝ)) →
      (∀ c ∈ caps,(B c).spacing⁻¹*(4*(2*τ)) ≤ (k₂ c:ℝ)) →
      ∀ {m I₁ I₂ dstep A₁ A₂ b₁ b₂ lossC lossD H childScale K Tloss : ℝ},
      0 < m → 0 ≤ H → 0 < childScale →
      m/(μ.real P*ν.real Q)=R^(-I₁)*R^(-I₂) →
      ((s₁ ×ˢ s₂).card:ℝ) ≤ R^(I₁+I₂+lossC) →
      (∀ c ∈ caps,(((A c).parents.card*(A c).threshold)*(2*k₂ c+1)^d₂:ℝ) ≤ R^(b₁+lossD)) →
      (∀ c ∈ caps,(((B c).parents.card*(B c).threshold)*(2*k₁ c+1)^d₁:ℝ) ≤ R^(b₂+lossD)) →
      A₁=I₁-dstep/2 → A₂=I₂-dstep/2 →
      C*R^dstep*childScale*(caps.card:ℝ) ≤ R^K →
      K+Tloss ≤ (26*σ)*(J:ℝ) →
      let α := (volume : Measure E).toSphere
      let ρ := actualGraphParameterMeasure (α.prod α)
      let rawChild := fun (i:L×D) => actualGraphChild ψ e Freq (μ.restrict (a i.1)) (ν.restrict (b i.2))
        (fun q=>f i.1 q) (fun q=>g i.2 q)
      let child := fun i p=>rawChild i p/(m:ℂ)
      let F := fun p=> (∑ i ∈ s₁×ˢs₂,rawChild i p)/((μ.real P*ν.real Q:ℝ):ℂ)
      (∀ i ∈ s₁×ˢs₂,childScale*(∫ p,‖child i p‖^2 ∂ρ) ≤ H) →
      (R^dstep*childScale)*(∫ p,‖F p‖^2 ∂ρ) ≤
        R^(-(A₁+A₂)+min b₁ b₂+lossC+lossD)*H+
          (4*Aw*(aperture⁻¹+5))^J*R^(-Tloss) := by
  classical
  have hdom' : ∀ e ∈ I,∀ w ∈ sphere (0:E) 1,∀ x ∈ S,(e,(w,x)) ∈ U :=
    fun e he w hw x hx=>hdom e he w (by simpa [mem_sphere,dist_zero_right] using hw) x hx
  obtain ⟨Mr,hMr,C,hC,Hr⟩ := actualGraphFourTransforms_complete_rejection hU hψ B₀ hI hS hcI hcS hdom hinv J
  obtain ⟨Mg,hMg,ε,hε,Hg⟩ := actualRetained_masked_energy_power_assembly hU hψ hflat
    hI hS hS hcS hcS hdom' hdom' hr hcollar hcollar
  let M := max Mr Mg
  refine ⟨M,hMr.trans (le_max_left _ _),ε,hε,C,hC,?_⟩
  intro e he he0 heε L D κ iL iLEq iD iDEq d₁ d₂ caps s₁ s₂ A B μ ν iμ iν iα a b P Q
    hda hdb hma hmb hsa hsb hP hQ β₁ β₂ f g hgrid hβ hβB hpart hf hg hfB hgB hfs hgs T₁ T₂ hdim
    ht₁ ht₂ htr₁ htr₂ τ s d δ W Freq R σ X Y Lscale aperture Aw k₁ k₂ hτ hs hd hδ hδ1 hW hFreq hR hσ
    hY hap hLscale hAw hX hXY hXL hFreqτ hWbudget hbudgetr hbudgeta hxyD hdiam₁ hdiam₂ hcell₁ hcell₂
    hS₁ hS₂ hβJ hfJ hgJ hwidth₁ hwidth₂ hsize₁ hsize₂ m I₁ I₂ dstep A₁ A₂ b₁ b₂ lossC lossD H childScale K Tloss
    hm hH hcs hratio hcount hdeg₁ hdeg₂ hA₁ hA₂ hCap hpow
  dsimp only
  intro hMax
  let α := (volume : Measure E).toSphere
  let ρ := actualGraphParameterMeasure (α.prod α)
  letI : IsFiniteMeasure ρ := actualGraphParameterMeasure_finite _
  let rawChild := fun (i:L×D) => actualGraphChild ψ e Freq (μ.restrict (a i.1)) (ν.restrict (b i.2))
    (fun q=>f i.1 q) (fun q=>g i.2 q)
  let child := fun i p=>rawChild i p/(m:ℂ)
  let F := fun p=> (∑ i ∈ s₁×ˢs₂,rawChild i p)/((μ.real P*ν.real Q:ℝ):ℂ)
  let w (c:κ) (p:ActualGraphAngles E×ℝ) := β₁ c p.1.1*β₂ c p.1.2
  let loss (c:κ) (i j:L×D) :=
    C*((μ.real (a i.1)*ν.real (b i.2))*(μ.real (a j.1)*ν.real (b j.2)))/m^2
  let q := 4*W/(Freq*τ)
  let Dgain := 4*Aw*(aperture⁻¹+5)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hDgain : 0 < Dgain := by dsimp [Dgain]; positivity
  have hqD : q ≤ Dgain*R^(-26*σ) := by
    have hZ : 1 ≤ R^σ := Real.one_le_rpow hR hσ
    have hXp : 0<X := (by positivity : 0<(R^σ)^10).trans_le hX
    have H := rejectionCombined_contraction hZ hX hY hap hLscale hXY hXL
    dsimp [q,Dgain]
    rw [hFreqτ]
    calc
      _  ≤  4*Aw*((1+rejectionSymbolBudget (R^σ) Lscale+(rejectionCapRadius (R^σ) Y aperture)⁻¹+Y/(R^σ)^30)/(X*(R^σ)^30)) := by
        calc
          _ ≤ (4*(Aw*(1+rejectionSymbolBudget (R^σ) Lscale+(rejectionCapRadius (R^σ) Y aperture)⁻¹+Y/(R^σ)^30)))/(X*(R^σ)^30) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWbudget (by norm_num)) (by positivity)
          _ = _ := by ring
      _  ≤  4*Aw*((aperture⁻¹+5)/(R^σ)^26) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by
        have hEq : ((R^σ)^26)⁻¹ = R^(-26*σ) := by
          rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ R),← Real.rpow_neg (by positivity : 0 ≤ R)]
          congr 1
          push_cast
          ring
        rw [div_eq_mul_inv,hEq]
        ring
  have hchildmeas (i:L×D) : Measurable (child i) :=
    (actualGraphChild_measurable hU hψ e Freq (hdom' e he)
      (μ.restrict (a i.1)) (ν.restrict (b i.2)) (fun q=>f i.1 q) (fun q=>g i.2 q) (hf i.1) (hg i.2)).div_const _
  have hchildB (i:L×D) (p:ActualGraphAngles E×ℝ) :
      ‖child i p‖ ≤ (μ.real (a i.1)*ν.real (b i.2))/m := by
    rw [show child i p=rawChild i p/(m:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
    apply div_le_div_of_nonneg_right _ hm.le
    simpa only [measureReal_restrict_apply_univ] using actualGraphChild_norm_le ψ e Freq
      (μ.restrict (a i.1)) (ν.restrict (b i.2)) (fun q=>f i.1 q) (fun q=>g i.2 q) (hfB i.1) (hgB i.2) p
  have hwmeas (c:κ) (hc:c ∈ caps) : Measurable (w c) :=
    ((hβ c hc).1.continuous.measurable.comp
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))).mul
    ((hβ c hc).2.continuous.measurable.comp
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)))
  have hwB (c:κ) (hc:c ∈ caps) (p:ActualGraphAngles E×ℝ) : 0 ≤ w c p ∧ w c p ≤ 1 :=
    ⟨mul_nonneg (hβB c hc _).1 (hβB c hc _).2.2.1,
      (mul_le_mul (hβB c hc _).2.1 (hβB c hc _).2.2.2 (hβB c hc _).2.2.1 zero_le_one).trans_eq (one_mul _)⟩
  have hintChild : ∀ i ∈ s₁×ˢs₂, Integrable (fun p=>‖child i p‖^2) ρ := by
    intro i hi
    apply (integrable_const (((μ.real (a i.1)*ν.real (b i.2))/m)^2)).mono'
      ((hchildmeas i).norm.pow_const 2).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hchildB i p) 2
  have hintEdge : ∀ c ∈ caps,∀ i ∈ s₁×ˢs₂,∀ j ∈ s₁×ˢs₂,
      Integrable (fun p=>(w c p:ℂ)*(child i p*conj (child j p))) ρ := by
    intro c hc i hi j hj
    apply (integrable_const (((μ.real (a i.1)*ν.real (b i.2))/m)*
      ((μ.real (a j.1)*ν.real (b j.2))/m))).mono'
    · exact (((Complex.continuous_ofReal.measurable.comp (hwmeas c hc)).mul
        ((hchildmeas i).mul ((Complex.conjCLE : ℂ→L[ℝ] ℂ).continuous.measurable.comp (hchildmeas j))))).aestronglyMeasurable
    · filter_upwards with p
      rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hwB c hc p).1]
      exact (mul_le_mul (hwB c hc p).2
        (mul_le_mul (hchildB i p) (hchildB j p) (norm_nonneg _) (by positivity))
        (by positivity) zero_le_one).trans_eq (one_mul _)
  have hsplit (p:ActualGraphAngles E×ℝ) : F p=
      ((R^(-I₁)*R^(-I₂):ℝ):ℂ)*∑ i ∈ s₁×ˢs₂,child i p := by
    rw [← hratio]
    dsimp [F,child]
    rw [← Finset.sum_div,Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne',Complex.ofReal_ne_zero.mpr hP.ne',Complex.ofReal_ne_zero.mpr hQ.ne'] <;> ring
  let Adj := fun c=>RetainedAdj (A c).active (B c).active (A c).scalar (B c).scalar (A c).angular (B c).angular τ
  have herror : ∀ c ∈ caps,∀ i ∈ s₁×ˢs₂,∀ j ∈ @Finset.filter _ (fun j=>¬Adj c i j) (Classical.decPred _) (s₁×ˢs₂),
      ‖∫ p,(w c p:ℂ)*(child i p*conj (child j p)) ∂ρ‖ ≤ loss c i j*q^J := by
    intro c hc i hi j hj
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_product.mp hi
    obtain ⟨hjs,hrej⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_product.mp hjs
    let x₁₀ : S := ⟨(A c).point i.1,(A c).point_mem i.1⟩
    let y₁₀ : S := ⟨(A c).point j.1,(A c).point_mem j.1⟩
    let x₂₀ : S := ⟨(B c).point i.2,(B c).point_mem i.2⟩
    let y₂₀ : S := ⟨(B c).point j.2,(B c).point_mem j.2⟩
    let μ₁ := μ.restrict (a i.1)
    let μ₂ := ν.restrict (b i.2)
    let ν₁ := μ.restrict (a j.1)
    let ν₂ := ν.restrict (b j.2)
    obtain ⟨hga,hgb,hgνa,hgνb,hgwa,hgwb,hgsa,hgsb⟩ := hgrid c hc
    have hclose : ∀ᵐ x ∂(μ₁.prod μ₂).prod (ν₁.prod ν₂),
        ‖e • (x.1.1:E)-e • (x₁₀:E)‖ ≤ s ∧ ‖e • (x.2.1:E)-e • (y₁₀:E)‖ ≤ s ∧
        ‖e • (x.1.2:E)-e • (x₂₀:E)‖ ≤ s ∧ ‖e • (x.2.2:E)-e • (y₂₀:E)‖ ≤ s ∧
        ‖e • (x.1.1:E)-e • (x.2.1:E)‖/τ ≤ W ∧ ‖e • (x.1.2:E)-e • (x.2.2:E)‖/τ ≤ W := by
      have hμ₁ : ∀ᵐ x ∂μ₁.prod μ₂,x.1 ∈ a i.1 :=
        (Measure.quasiMeasurePreserving_fst (μ:=μ₁) (ν:=μ₂)).tendsto_ae.eventually (ae_restrict_mem (hma _ hi₁))
      have hμ₂ : ∀ᵐ x ∂μ₁.prod μ₂,x.2 ∈ b i.2 :=
        (Measure.quasiMeasurePreserving_snd (μ:=μ₁) (ν:=μ₂)).tendsto_ae.eventually (ae_restrict_mem (hmb _ hi₂))
      have hν₁ : ∀ᵐ x ∂ν₁.prod ν₂,x.1 ∈ a j.1 :=
        (Measure.quasiMeasurePreserving_fst (μ:=ν₁) (ν:=ν₂)).tendsto_ae.eventually (ae_restrict_mem (hma _ hj₁))
      have hν₂ : ∀ᵐ x ∂ν₁.prod ν₂,x.2 ∈ b j.2 :=
        (Measure.quasiMeasurePreserving_snd (μ:=ν₁) (ν:=ν₂)).tendsto_ae.eventually (ae_restrict_mem (hmb _ hj₂))
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ₁.prod μ₂) (ν:=ν₁.prod ν₂)).tendsto_ae.eventually (hμ₁.and hμ₂),
        (Measure.quasiMeasurePreserving_snd (μ:=μ₁.prod μ₂) (ν:=ν₁.prod ν₂)).tendsto_ae.eventually (hν₁.and hν₂)] with x hx hy
      have H₁ := hcell₁ c hc i.1 hi₁ x.1.1 hx.1
      have H₂ := hcell₁ c hc j.1 hj₁ x.2.1 hy.1
      have H₃ := hcell₂ c hc i.2 hi₂ x.1.2 hx.2
      have H₄ := hcell₂ c hc j.2 hj₂ x.2.2 hy.2
      refine ⟨H₁,H₂,H₃,H₄,?_,?_⟩
      · apply (div_le_iff₀ hτ).mpr
        have h := (norm_sub_le (e • (x.1.1:E)-e • (A c).point i.1)
          (e • (x.2.1:E)-e • (A c).point j.1))
        have h2 := norm_add_le ((e • (x.1.1:E)-e • (A c).point i.1)-
          (e • (x.2.1:E)-e • (A c).point j.1)) (e • (A c).point i.1-e • (A c).point j.1)
        rw [show (e • (x.1.1:E)-e • (A c).point i.1)-(e • (x.2.1:E)-e • (A c).point j.1)+
          (e • (A c).point i.1-e • (A c).point j.1)=e • (x.1.1:E)-e • (x.2.1:E) by abel] at h2
        linarith [hdiam₁ c hc i.1 j.1]
      · apply (div_le_iff₀ hτ).mpr
        have h := (norm_sub_le (e • (x.1.2:E)-e • (B c).point i.2)
          (e • (x.2.2:E)-e • (B c).point j.2))
        have h2 := norm_add_le ((e • (x.1.2:E)-e • (B c).point i.2)-
          (e • (x.2.2:E)-e • (B c).point j.2)) (e • (B c).point i.2-e • (B c).point j.2)
        rw [show (e • (x.1.2:E)-e • (B c).point i.2)-(e • (x.2.2:E)-e • (B c).point j.2)+
          (e • (B c).point i.2-e • (B c).point j.2)=e • (x.1.2:E)-e • (x.2.2:E) by abel] at h2
        linarith [hdiam₂ c hc i.2 j.2]
    have hnot : ¬(0 < incidenceMass (μ:=α) (ν:=μ₁) (fun q=>β₁ c q) (fun q=>f i.1 q) ∧
      0 < incidenceMass (μ:=α) (ν:=μ₂) (fun q=>β₂ c q) (fun q=>g i.2 q) ∧
      0 < incidenceMass (μ:=α) (ν:=ν₁) (fun q=>β₁ c q) (fun q=>f j.1 q) ∧
      0 < incidenceMass (μ:=α) (ν:=ν₂) (fun q=>β₂ c q) (fun q=>g j.2 q) ∧
      |actualGraphScalarSum ψ e (A c).capCenter (B c).capCenter x₁₀ y₁₀ x₂₀ y₂₀| ≤ τ ∧
      ‖e • retainedAngular ψ (e,(((A c).capCenter:E),(x₁₀:E)))-e • retainedAngular ψ (e,(((A c).capCenter:E),(y₁₀:E)))‖ ≤ τ ∧
      ‖e • retainedAngular ψ (e,(((B c).capCenter:E),(x₂₀:E)))-e • retainedAngular ψ (e,(((B c).capCenter:E),(y₂₀:E)))‖ ≤ τ) := by
      intro hh
      apply hrej
      have ha' (l:L) : (A c).active l ↔ 0 < incidenceMass (μ:=α) (ν:=μ.restrict (a l))
          (fun q=>β₁ c q) (fun q=>f l q) := by
        unfold ActualRetainedMaskedGrid.active
        rw [hga,hgνa]
        have hW : (A c).weight = (fun q:DirectionSphere E=>β₁ c q) := by funext q; exact hgwa q
        have hb' : retainedMaskedSymbol (A c).F (A c).n (A c).capCenter (A c).symbol l =
            (fun (q:DirectionSphere E) (x:S)=>f l q x) := by funext q x; exact hgsa l q x
        rw [hW,hb']
      have hb' (l:D) : (B c).active l ↔ 0 < incidenceMass (μ:=α) (ν:=ν.restrict (b l))
          (fun q=>β₂ c q) (fun q=>g l q) := by
        unfold ActualRetainedMaskedGrid.active
        rw [hgb,hgνb]
        have hW : (B c).weight = (fun q:DirectionSphere E=>β₂ c q) := by funext q; exact hgwb q
        have hb'' : retainedMaskedSymbol (B c).F (B c).n (B c).capCenter (B c).symbol l =
            (fun (q:DirectionSphere E) (x:S)=>g l q x) := by funext q x; exact hgsb l q x
        rw [hW,hb'']
      unfold Adj RetainedAdj ActualRetainedMaskedGrid.scalar ActualRetainedMaskedGrid.angular
      exact ⟨(ha' _).mpr hh.1,(hb' _).mpr hh.2.1,(ha' _).mpr hh.2.2.1,(hb' _).mpr hh.2.2.2.1,
        hh.2.2.2.2.2.1,hh.2.2.2.2.2.2,hh.2.2.2.2.1⟩
    have H := Hr e he (A c).capCenter (B c).capCenter (T₁ c) (T₂ c)
      (ht₁ c hc) (ht₂ c hc) (htr₁ c hc) (htr₂ c hc) hdim x₁₀ y₁₀ x₂₀ y₂₀
      hτ hs hd hδ hδ1 hW hFreq (hdiam₁ c hc _ _) (hdiam₂ c hc _ _)
      ((mul_le_mul_of_nonneg_right (le_max_left Mr Mg) (by positivity)).trans hbudgetr)
      ((mul_le_mul_of_nonneg_right (le_max_left Mr Mg) (by positivity)).trans hbudgeta)
      μ₁ μ₂ ν₁ ν₂ (β₁ c) (β₂ c) (f i.1) (g i.2) (f j.1) (g j.2)
      (hβ c hc).1 (hβ c hc).2 (hf _) (hg _) (hf _) (hg _)
      (fun q=>⟨(hβB c hc q).1,(hβB c hc q).2.1⟩)
      (fun q=>(hβB c hc q).2.2) (hfB _) (hgB _) (hfB _) (hgB _)
      (hS₁ c hc) (hS₂ c hc) hclose
      (fun x=>⟨hfs _ x,hgs _ x,hfs _ x,hgs _ x⟩)
      (fun w hw k hk=>⟨(hβJ c hc w hw k hk).1,(hβJ c hc w hw k hk).2,
        fun x=>⟨hfJ _ x w hw k hk,hgJ _ x w hw k hk,hfJ _ x w hw k hk,hgJ _ x w hw k hk⟩⟩) hnot
    change ‖∫ p,(w c p:ℂ)*((rawChild i p/(m:ℂ))*conj (rawChild j p/(m:ℂ))) ∂ρ‖ ≤ _
    rw [actualGraph_normalized_child_edge_factor ψ e Freq (α.prod α) μ₁ μ₂ ν₁ ν₂
      (fun q=>β₁ c q.1*β₂ c q.2) (fun q=>f i.1 q) (fun q=>g i.2 q)
      (fun q=>f j.1 q) (fun q=>g j.2 q) hm]
    refine (div_le_div_of_nonneg_right H (sq_nonneg m)).trans_eq ?_
    simp only [loss,q,μ₁,μ₂,ν₁,ν₂,measureReal_restrict_apply_univ]
    ring
  have hLoss : ((R^(-I₁)*R^(-I₂))^2*R^dstep*childScale)*
      ∑ c ∈ caps,∑ i ∈ s₁×ˢs₂,∑ j ∈ @Finset.filter _ (fun j=>¬Adj c i j) (Classical.decPred _) (s₁×ˢs₂),
        loss c i j ≤ R^K := by
    let route (c:κ) (i j:L×D) := if Adj c i j then GraphRoute.retained else GraphRoute.radial
    have hMass := actualGraph_rejected_cells_mass_sum μ ν s₁ s₂ (s₁×ˢs₂) caps (by simp) route
      a b P Q hda hdb hma hmb hsa hsb (fun _=>C) (fun _ _=>hC)
    have heq : (∑ c ∈ caps,∑ i ∈ s₁×ˢs₂,∑ j ∈ @Finset.filter _ (fun j=>¬Adj c i j) (Classical.decPred _) (s₁×ˢs₂),
        loss c i j) =
      (∑ c ∈ caps,∑ i ∈ s₁×ˢs₂,∑ j ∈ (s₁×ˢs₂).filter (fun j=>route c i j≠.retained),
        C*((μ.real (a i.1)*ν.real (b i.2))*(μ.real (a j.1)*ν.real (b j.2))))/m^2 := by
      simp only [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr
      · ext j; simp only [Finset.mem_filter,route]; by_cases h : Adj c i j <;> simp [h]
      · intro j hj; rfl
    rw [heq]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMass (sq_nonneg m)) (by positivity)).trans ?_
    rw [← hratio]
    simp only [Finset.sum_const,nsmul_eq_mul]
    have hEq : ((m/(μ.real P*ν.real Q))^2*R^dstep*childScale)*
        (((caps.card:ℝ)*C*((μ.real P)^2*(ν.real Q)^2))/m^2) =
        C*R^dstep*childScale*(caps.card:ℝ) := by field_simp; ring
    exact hEq.le.trans hCap
  exact Hg e he he0 heε ρ (s₁×ˢs₂) caps A B τ k₁ k₂
    (fun c hc=>(add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Mr Mg) (A c).spatialRadius_nonneg) (A c).capRadius_nonneg) _).trans (hwidth₁ c hc))
    (fun c hc=>(add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Mr Mg) (B c).spatialRadius_nonneg) (B c).capRadius_nonneg) _).trans (hwidth₂ c hc))
    hsize₁ hsize₂ child w F loss hR hH hcs hcount hdeg₁ hdeg₂ hA₁ hA₂ hsplit hMax
    (fun p c hc=>(hwB c hc p).1) (fun p=>hpart p.1) hintChild hintEdge hq hDgain hqD J hpow herror hLoss

end
end Falconer
