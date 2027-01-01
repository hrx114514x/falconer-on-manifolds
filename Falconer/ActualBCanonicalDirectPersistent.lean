import Falconer.ActualBCanonicalOnACollar
import Falconer.ActualBCanonicalPersistentReachedChild
import Falconer.ActualBCanonicalPersistentCarrier
import Falconer.ActualBFullRadiusSubset
import Falconer.ActualBOriginalChildPhysical
open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal BigOperators InnerProductSpace
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
set_option maxHeartbeats 4000000 in
/-- Direct B on concrete original anchored normalized symbols.
Original child H bounds involve only remaining descriptors and
Leibniz words, while old full test support and normalized child
energy are both obtained by actual canonical constructions. -/
theorem ActualBRuleOnACollar.direct_reached_persistent (n J mOrder : ℕ)
    [Fact (Module.finrank ℝ E=n+2)] [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (Ψ : ℝ×(E×E)→ℝ) {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (εA M ε C Ccap : ℝ) (HB : ActualBRuleOnACollar n J Ψ εA M ε C Ccap)
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (pole : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖pole‖=1) (ho : ∀ v,⟪pole,T v⟫_ℝ=0)
    (hL : ∀ t v,L (t,v)=t • pole+T v)
    (hsupp : tsupport η⊆{q | 0<(L.symm q).1}) :
    ∃ Cmask≥(1:ℝ), ∃ Camp≥(1:ℝ), ∃ Cword≥(0:ℝ),
    let S := closedBall (0:E) (1/10)
    ∀ e, 0<e → e≤εA/2 → e<ε →
      ∀ (basis : OrthonormalBasis (Fin (n+2)) ℝ E) (o : E) (cube : FrostmanCube (n+2))
      (N a p g₁ g₂ level : ℕ) (ha₁ : a≤g₁) (ha₂ : a≤g₂) (hg₁ : g₁≤p) (hg₂ : g₂≤p) (hpN : p≤N)
      (leaves₁ leaves₂ : Finset (FrostmanCube.GridLeaf (n+2) N))
      (parent₁ parent₂ : List (Fin (n+2)→Bool)) (hlen₁ : parent₁.length=a) (hlen₂ : parent₂.length=a)
      (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (F G : E≃ᵐ E) (X₀ Y₀ : Set E) (hX₀ : MeasurableSet X₀) (hY₀ : MeasurableSet Y₀)
      (hXS : ∀ x∈X₀,F x∈S) (hYS : ∀ y∈Y₀,G y∈S),
      (∀ x∈X₀, nearShellCoordinates basis o (e • F x)∈cube.gridLeafUnion leaves₁ ∧
        e • F x∈suffixPhysicalCube basis o (cube.descend parent₁)) →
      (∀ y∈Y₀, nearShellCoordinates basis o (e • G y)∈cube.gridLeafUnion leaves₂ ∧
        e • G y∈suffixPhysicalCube basis o (cube.descend parent₂)) →
      (∀ j : bCanonicalOccupiedPrefixes leaves₁ p, e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈S) →
      (∀ j : bCanonicalOccupiedPrefixes leaves₂ p, e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈S) →
      ∀ (Φ₁ Φ₂ : E×E→ℝ),
      Measurable Φ₁ → Measurable Φ₂ →
      (∀ w : DirectionSphere E,∀ x∈X₀, Φ₁ (w,x)=e*Ψ (e,(w,F x))) →
      (∀ w : DirectionSphere E,∀ y∈Y₀, Φ₂ (w,y)=e*Ψ (e,(w,G y))) →
      (∀ w∈sphere (0:E) 1,∀ x∈S,(e,(w,x))∈U) →
      ∀ (Tests : FullAnchorTests (MaskDescriptor×List (Fin (n+2)→Bool)) E)
      (nMask : ℕ) (s₁ s₂ r₁ r₂ : Finset MaskDescriptor) (w₀₁ w₀₂ : DirectionSphere E)
      (mLeft mRight : E→ℂ) (ex ey : E→H) (ξ₁ ξ₂ : H)
      (word₁ word₂ : List (Fin (Module.finrank ℝ V))) (amp₁ amp₂ Wnorm₁ Wnorm₂ Dscale : ℝ),
      Measurable mLeft → Measurable mRight → (∀ x,‖mLeft x‖≤1) → (∀ x,‖mRight x‖≤1) →
      Measurable ex → Measurable ey → Camp≤amp₁ → Camp≤amp₂ → 1≤Dscale → 1≤Wnorm₁ → 1≤Wnorm₂ →
      r₁⊆s₁ → r₂⊆s₂ → (∀ D∈r₁,D.1≤p) → (∀ D∈r₂,D.1≤p) →
      (∀ D∈s₁,D.1≤N) → (∀ D∈s₂,D.1≤N) → (p,p-g₁,false)∈s₁ → (p,p-g₂,false)∈s₂ →
      (∀ D∈s₁,∀ k : List (Fin (n+2)→Bool), Tests.radius (D,k)≤1/2 ∧ (Tests.radius (D,k))⁻¹≤Dscale) →
      (∀ D∈s₂,∀ k : List (Fin (n+2)→Bool), Tests.radius (D,k)≤1/2 ∧ (Tests.radius (D,k))⁻¹≤Dscale) →
      word₁.length≤ mOrder → word₂.length≤ mOrder →
      ∀ (τ δ W Freq R σ X Y Lscale aperture Aw Jtest c : ℝ) (threshold₁ threshold₂ k₁ k₂ : ℕ),
      let P := shellGraphNormalizedParent S F X₀
      let Q := shellGraphNormalizedParent S G Y₀
      let B := Real.sqrt ((n+2:ℕ):ℝ)*cube.side
      let hs := B/(2:ℝ)^p
      let hD := B/(2:ℝ)^a
      let rad₁ := B/(2:ℝ)^g₁
      let rad₂ := B/(2:ℝ)^g₂
      let width := directionTestWidth R σ Jtest (level+1:ℕ) p
      let f₁ := fun word s => bCanonicalCarrier Tests N nMask s w₀₁ basis o cube e F mLeft η L pole T word Wnorm₁ ex ξ₁ amp₁
      let f₂ := fun word s => bCanonicalCarrier Tests N nMask s w₀₂ basis o cube e G mRight η L pole T word Wnorm₂ ey ξ₂ amp₂
      (max 1 (s₁.card:ℝ))*Cmask*Dscale≤W → (max 1 (s₂.card:ℝ))*Cmask*Dscale≤W →
      (max 1 (s₁.card:ℝ))*Cmask*Dscale≤Wnorm₁ → (max 1 (s₂.card:ℝ))*Cmask*Dscale≤Wnorm₂ →
      (∀ v : bCanonicalOccupiedPrefixes leaves₁ p,
        Tests.good (nMask+1) ((p,p-g₁,false),v.val)⊆retainedPhysicalParallelGood Finset.univ Ψ e
          (fun j : bCanonicalOccupiedPrefixes leaves₁ p=>e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val))
          v rad₁ (directionTestWidth R σ Jtest level p) (threshold₁:ℝ≥0∞)) →
      (∀ v : bCanonicalOccupiedPrefixes leaves₂ p,
        Tests.good (nMask+1) ((p,p-g₂,false),v.val)⊆retainedPhysicalParallelGood Finset.univ Ψ e
          (fun j : bCanonicalOccupiedPrefixes leaves₂ p=>e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val))
          v rad₂ (directionTestWidth R σ Jtest level p) (threshold₂:ℝ≥0∞)) →
      0<μ.real X₀ → 0<ν.real Y₀ → 0<τ → 0<δ → δ≤1 → 1≤W → 0<Freq → 1≤R → 0≤σ →
      0<Y → 0<aperture → 0≤Lscale → 1≤Aw → 0<Jtest → 0<c →
      (R^σ)^10≤X → Y≤X*(R^σ)^2 → Lscale≤X*(R^σ)^2 → Freq*τ=X*(R^σ)^30 →
      W≤Aw*(1+rejectionSymbolBudget (R^σ) Lscale+(rejectionCapRadius (R^σ) Y aperture)⁻¹+Y/(R^σ)^30) →
      Ccap*δ⁻¹≤W → 4*c*(M*B)*R^(50*σ)≤R^(500*σ)/Jtest →
      M*(4*hs+hD*δ+hD*δ)≤τ/2 → M*(2*hs+hD*δ)≤τ/(2*((n+1:ℕ)+1)) →
      2*hs+hD≤W*τ → τ+τ+M*rad₁*δ≤width → τ+τ+M*rad₂*δ≤width →
      (cube.side/(2:ℝ)^p)⁻¹*(4*(2*τ))≤(k₁:ℝ) → (cube.side/(2:ℝ)^p)⁻¹*(4*(2*τ))≤(k₂:ℝ) →
      ∀ {M₁ M₂ m₁ m₂ Pparent Pchild : ℝ} (hM₁ : 0<M₁) (hM₂ : 0<M₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
        (hPparent : 0<Pparent) (hPchild : 0<Pchild) {I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD H childScale K Tloss : ℝ},
      0≤H→0<childScale→(m₁*m₂)/(M₁*M₂)=R^(-I₁)*R^(-I₂) →
      R^dstep*childScale=(Freq/Pparent)^(n+2) → childScale=(Freq/Pchild)^(n+2) →
      ∀ Kmass:ℝ, 0≤Kmass → (μ.real X₀*ν.real Y₀)/(M₁*M₂)≤Kmass →
      (((bCanonicalParentPrefixes leaves₁ a p parent₁).card*(bCanonicalParentPrefixes leaves₂ a p parent₂).card:ℕ):ℝ)≤R^(I₁+I₂+lossC) →
      (((2^((n+2)*(g₁-a))*threshold₁)*(2*k₂+1)^(n+2):ℕ):ℝ)≤R^(bcost₁+lossD) →
      (((2^((n+2)*(g₂-a))*threshold₂)*(2*k₁+1)^(n+2):ℕ):ℝ)≤R^(bcost₂+lossD) →
      A₁=I₁-dstep/2 → A₂=I₂-dstep/2 →
      C*R^dstep*childScale*(16/δ+1)^(2*(n+2))≤R^K →
      K+Tloss≤(26*σ)*(J:ℝ) →
      (∀ i : bCanonicalParentPrefixes leaves₁ a p parent₁,∀ j : bCanonicalParentPrefixes leaves₂ a p parent₂,
        ∀ u : Fin (endpointWordSplits word₁).length, ∀ v : Fin (endpointWordSplits word₂).length,
        shellNamedH μ ν
          (shellGraphOriginalChild S F X₀ (bCanonicalCell basis o cube e P i.val))
          (shellGraphOriginalChild S G Y₀ (bCanonicalCell basis o cube e Q j.val))
          m₁ m₂ Φ₁ Φ₂ (f₁ ((endpointWordSplits word₁)[u]).2 (s₁\r₁))
          (f₂ ((endpointWordSplits word₂)[v]).2 (s₂\r₂)) (n+2) Pchild Freq≤ENNReal.ofReal H) →
      let charge := ((2:ℝ)^word₁.length*(2:ℝ)^word₂.length)^2*(Cword*Cword)^2
      shellNamedH μ ν X₀ Y₀ M₁ M₂ Φ₁ Φ₂ (f₁ word₁ s₁) (f₂ word₂ s₂) (n+2) Pparent Freq ≤
        ENNReal.ofReal (R^(-(A₁+A₂)+min bcost₁ bcost₂+lossC+lossD)*(charge*H)+
          Kmass^2*((4*Aw*(aperture⁻¹+5))^J*R^(-Tloss))) := by
  classical
  obtain ⟨Cm,hCm,Ca,hCa,HC⟩ := bCanonicalCarrier_budget_persistent (E:=E) (H:=H) (d:=n+2)
    (n+1) J mOrder η hη hηc L pole T he ho hsupp
  obtain ⟨Cr,hCr,Ar,hAr,Cword,hCword,HR⟩ := bCanonical_named_reached_child_persistent (E:=E) (H:=H) (d:=n+2)
    (n+1) J mOrder η hη hηc L pole T he ho hsupp
  let Cmask := max Cm Cr
  let Camp := max Ca Ar
  refine ⟨Cmask,hCm.trans (le_max_left _ _),Camp,hCa.trans (le_max_left _ _),Cword,hCword,?_⟩
  unfold ActualBRuleOnACollar at HB
  dsimp only
  intro e he0 heA heε basis o cube N a p g₁ g₂ level ha₁ ha₂ hg₁ hg₂ hpN leaves₁ leaves₂ parent₁ parent₂ hlen₁ hlen₂
    μ ν instμ instν F G X₀ Y₀ hX₀ hY₀ hXS hYS hPsource hQsource hpoint₁ hpoint₂
    Φ₁ Φ₂ hΦ₁ hΦ₂ hP₁ hP₂ hdom Tests nMask s₁ s₂ r₁ r₂ w₀₁ w₀₂ mLeft mRight ex ey ξ₁ ξ₂ word₁ word₂ amp₁ amp₂ Wnorm₁ Wnorm₂ Dscale
    hmLeft hmRight hmB₁ hmB₂ hex hey hamp₁ hamp₂ hDscale hWnorm₁ hWnorm₂ hr₁ hr₂ hreach₁ hreach₂ hdesc₁ hdesc₂ hmem₁ hmem₂ hradius₁ hradius₂ hword₁ hword₂
    τ δ W Freq R σ X Y Lscale aperture Aw Jtest c threshold₁ threshold₂ k₁ k₂ hbudget₁ hbudget₂ hbudgetN₁ hbudgetN₂ hFactual₁ hFactual₂
    hμ hν hτ hδ hδ₁ hW hFreq hR hσ hY hap hLscale hAw hJtest hc hX hXY hXL hFreqτ hWbudget hcapW hsmall
    hDr hDa hxyD hwidth₁ hwidth₂ hk₁ hk₂ M₁ M₂ m₁ m₂ Pparent Pchild hM₁ hM₂ hm₁ hm₂ hPparent hPchild
    I₁ I₂ dstep A₁ A₂ bcost₁ bcost₂ lossC lossD Hchild childScale K Tloss hH hchildScale hratio hParentScale hChildScale
    Kmass hKmass hKrat hcount hdegree₁ hdegree₂ hA₁ hA₂ hCapCost hPow hChild
  let S := closedBall (0:E) (1/10)
  let P := shellGraphNormalizedParent S F X₀
  let Q := shellGraphNormalizedParent S G Y₀
  let f₁ := fun word s => bCanonicalCarrier Tests N nMask s w₀₁ basis o cube e F mLeft η L pole T word Wnorm₁ ex ξ₁ amp₁
  let f₂ := fun word s => bCanonicalCarrier Tests N nMask s w₀₂ basis o cube e G mRight η L pole T word Wnorm₂ ey ξ₂ amp₂
  have hbud₁ (K:ℝ) (hK:K≤Cmask) : max 1 (s₁.card:ℝ)*K*Dscale≤W :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (zero_le_one.trans hDscale)).trans hbudget₁
  have hbud₂ (K:ℝ) (hK:K≤Cmask) : max 1 (s₂.card:ℝ)*K*Dscale≤W :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (zero_le_one.trans hDscale)).trans hbudget₂
  have hbudN₁ (K:ℝ) (hK:K≤Cmask) : max 1 (s₁.card:ℝ)*K*Dscale≤Wnorm₁ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (zero_le_one.trans hDscale)).trans hbudgetN₁
  have hbudN₂ (K:ℝ) (hK:K≤Cmask) : max 1 (s₂.card:ℝ)*K*Dscale≤Wnorm₂ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (zero_le_one.trans hDscale)).trans hbudgetN₂
  obtain ⟨hf₁,hsm₁,hB₁,hj₁⟩ := HC Tests N nMask s₁ w₀₁ basis o cube e F mLeft hmLeft hmB₁ hdesc₁ word₁ hword₁ Wnorm₁ W Dscale hDscale
    (hbudN₁ Cm (le_max_left _ _)) hWnorm₁ (hbud₁ Cm (le_max_left _ _)) hW (fun D hD k=>hradius₁ D hD k.val) ex hex ξ₁ amp₁ ((le_max_left _ _).trans hamp₁)
  obtain ⟨hf₂,hsm₂,hB₂,hj₂⟩ := HC Tests N nMask s₂ w₀₂ basis o cube e G mRight hmRight hmB₂ hdesc₂ word₂ hword₂ Wnorm₂ W Dscale hDscale
    (hbudN₂ Cm (le_max_left _ _)) hWnorm₂ (hbud₂ Cm (le_max_left _ _)) hW (fun D hD k=>hradius₂ D hD k.val) ey hey ξ₂ amp₂ ((le_max_left _ _).trans hamp₂)
  have hTest₁ := bCanonicalLiftProfile_full_original_subset_cert (S:=S) Tests N nMask a g₁ p hg₁ hpN s₁ hmem₁ w₀₁
    basis o cube e F mLeft η L pole T he ho hL hsupp word₁ Wnorm₁ ex ξ₁ amp₁ leaves₁ parent₁ Ψ
    (Real.sqrt ((n+2:ℕ):ℝ)*cube.side/(2:ℝ)^g₁) (directionTestWidth R σ Jtest level p) threshold₁ P hFactual₁
  have hTest₂ := bCanonicalLiftProfile_full_original_subset_cert (S:=S) Tests N nMask a g₂ p hg₂ hpN s₂ hmem₂ w₀₂
    basis o cube e G mRight η L pole T he ho hL hsupp word₂ Wnorm₂ ey ξ₂ amp₂ leaves₂ parent₂ Ψ
    (Real.sqrt ((n+2:ℕ):ℝ)*cube.side/(2:ℝ)^g₂) (directionTestWidth R σ Jtest level p) threshold₂ Q hFactual₂
  let charge := ((2:ℝ)^word₁.length*(2:ℝ)^word₂.length)^2*(Cword*Cword)^2
  have hcharge : 0≤charge := by dsimp [charge]; positivity
  have hChild' (i : bCanonicalParentPrefixes leaves₁ a p parent₁) (j : bCanonicalParentPrefixes leaves₂ a p parent₂) :
      shellNamedH μ ν
          (shellGraphOriginalChild S F X₀ (bCanonicalCell basis o cube e P i.val))
          (shellGraphOriginalChild S G Y₀ (bCanonicalCell basis o cube e Q j.val))
          m₁ m₂ Φ₁ Φ₂ (f₁ word₁ s₁) (f₂ word₂ s₂) (n+2) Pchild Freq≤ENNReal.ofReal (charge*Hchild) := by
    let Xc := shellGraphOriginalChild S F X₀ (bCanonicalCell basis o cube e P i.val)
    let Yc := shellGraphOriginalChild S G Y₀ (bCanonicalCell basis o cube e Q j.val)
    have hXc : MeasurableSet Xc := shellGraphOriginalChild_measurable isClosed_closedBall.measurableSet F hX₀
      (bCanonicalCell_measurable basis o cube e P (shellGraphNormalizedParent_measurable F hX₀) i.val)
    have hYc : MeasurableSet Yc := shellGraphOriginalChild_measurable isClosed_closedBall.measurableSet G hY₀
      (bCanonicalCell_measurable basis o cube e Q (shellGraphNormalizedParent_measurable G hY₀) j.val)
    have hXchild (x:E) (hx:x∈Xc) : e • F x∈suffixPhysicalCube basis o (cube.descend i.val) := by
      rw [show Xc=X₀∩{x | e • F x∈suffixPhysicalCube basis o (cube.descend i.val)} from
        shellGraphOriginalChild_canonical_eq F X₀ hXS basis o cube e i.val] at hx
      exact hx.2
    have hYchild (y:E) (hy:y∈Yc) : e • G y∈suffixPhysicalCube basis o (cube.descend j.val) := by
      rw [show Yc=Y₀∩{y | e • G y∈suffixPhysicalCube basis o (cube.descend j.val)} from
        shellGraphOriginalChild_canonical_eq G Y₀ hYS basis o cube e j.val] at hy
      exact hy.2
    have HH := HR (S:=S) isClosed_closedBall.measurableSet F G μ ν Xc Yc hXc hYc
      (fun x hx=>hXS x hx.1) (fun y hy=>hYS y hy.1) hU hΨ e m₁ m₂ hdom Φ₁ Φ₂ hΦ₁ hΦ₂
      (fun w x hx=>hP₁ w x hx.1) (fun w y hy=>hP₂ w y hy.1)
      Tests N nMask p hpN s₁ s₂ r₁ r₂ w₀₁ w₀₂ basis o cube i.val j.val
      (bCanonicalParent_length leaves₁ a p hpN parent₁ i) (bCanonicalParent_length leaves₂ a p hpN parent₂ j)
      (suffixPhysicalCentre basis o (cube.descend i.val)) (suffixPhysicalCentre basis o (cube.descend j.val))
      (suffixPhysicalCentre_mem basis o _) (suffixPhysicalCentre_mem basis o _)
      mLeft mRight hmLeft hmRight hmB₁ hmB₂ word₁ word₂ ex ey hex hey ξ₁ ξ₂ amp₁ amp₂ Wnorm₁ Wnorm₂ Dscale
      ((le_max_right _ _).trans hamp₁) ((le_max_right _ _).trans hamp₂) hDscale hWnorm₁ hWnorm₂ hr₁ hr₂ hreach₁ hreach₂ hdesc₁ hdesc₂ hradius₁ hradius₂
      (hbudN₁ Cr (le_max_right _ _)) (hbudN₂ Cr (le_max_right _ _)) hword₁ hword₂ hXchild hYchild hFreq hPchild (ENNReal.ofReal Hchild) (hChild i j)
    have hC : ((2:ℝ≥0∞)^word₁.length*(2:ℝ≥0∞)^word₂.length)^2*
        (ENNReal.ofReal Cword*ENNReal.ofReal Cword)^2*ENNReal.ofReal Hchild = ENNReal.ofReal (charge*Hchild) := by
      dsimp [charge]
      rw [ENNReal.ofReal_mul (by positivity : 0≤((2:ℝ)^word₁.length*(2:ℝ)^word₂.length)^2*(Cword*Cword)^2),
        ENNReal.ofReal_mul (by positivity : 0≤((2:ℝ)^word₁.length*(2:ℝ)^word₂.length)^2),
        ENNReal.ofReal_pow (by positivity : 0≤(2:ℝ)^word₁.length*(2:ℝ)^word₂.length),
        ENNReal.ofReal_pow (mul_nonneg hCword hCword),
        ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^word₁.length),ENNReal.ofReal_mul hCword]
      norm_num [ENNReal.ofReal_pow]
    exact HH.trans_eq hC
  exact HB e he0 heA heε basis o cube N a p g₁ g₂ level ha₁ ha₂ hg₁ hg₂ hpN leaves₁ leaves₂ parent₁ parent₂ hlen₁ hlen₂
    μ ν F G X₀ Y₀ hX₀ hY₀ hXS hYS hPsource hQsource hpoint₁ hpoint₂ Φ₁ Φ₂ (f₁ word₁ s₁) (f₂ word₂ s₂)
    hΦ₁ hΦ₂ hf₁ hf₂ hP₁ hP₂ hsm₁ hsm₂ hB₁ hB₂ τ δ W Freq R σ X Y Lscale aperture Aw Jtest c threshold₁ threshold₂ k₁ k₂
    hTest₁ hTest₂ hμ hν hτ hδ hδ₁ hW hFreq hR hσ hY hap hLscale hAw hJtest hc hX hXY hXL hFreqτ hWbudget hcapW hsmall
    hDr hDa hxyD hwidth₁ hwidth₂ hk₁ hk₂ hj₁ hj₂ hM₁ hM₂ hm₁ hm₂ hPparent hPchild
    (I₁:=I₁) (I₂:=I₂) (dstep:=dstep) (A₁:=A₁) (A₂:=A₂) (bcost₁:=bcost₁) (bcost₂:=bcost₂) (lossC:=lossC) (lossD:=lossD)
    (H:=charge*Hchild) (childScale:=childScale) (K:=K) (Tloss:=Tloss)
    (mul_nonneg hcharge hH) hchildScale hratio hParentScale hChildScale Kmass hKmass hKrat hcount hdegree₁ hdegree₂ hA₁ hA₂ hCapCost hPow hChild'
end
end Falconer
