import Falconer.RenActualBushScaleData
import Falconer.RenWeakCVFreeze
import Falconer.RenAffinePlateMesh

namespace Falconer
noncomputable section
open Set MeasureTheory Metric Finset Filter
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical
variable {d m : ℕ}
set_option maxHeartbeats 2000000

theorem renBushGraph_weak_scale_data
    (P : Finset (Fin d → ℤ)) (S : Finset (RenGraphNetTube d))
    (G : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (o : Fin d → ℝ)
    (hP : P.Nonempty) (hS : S.Nonempty)
    (hd : 0 < d) (hm : 2 ≤ m) (hdim : m-1 ≤ Module.finrank ℝ (RenKakeyaSpace d))
    {R δ C ε κ s cT CP A K η : ℝ} (N : ℕ) (hRN : R=(2:ℝ)^N) (hδeq : δ=R⁻¹)
    (hC : 0≤C) (hε : 0<ε) (hκ : 0<κ) (hκ1 : κ≤1)
    (hcT : 0<cT) (hCP : 0<CP) (hA : 1≤A) (hK : 0≤K)
    (hChoose : renFurstPlateChoice (2*(d:ℝ))*ε/κ ≤ 1)
    (hbound : ∀ p ∈ P, ‖renBushPhysicalCenter (renBushStdFrame d) o δ p‖ ≤ 1)
    (hCanon : ∀ t ∈ S, t.canonical) (hSlope : ∀ t ∈ S, ∀ j, |t.sl δ j| ≤ 2)
    (hHit : ∀ p ∈ P, ∀ t ∈ S, (p,t)∈G →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hTube : ∀ t ∈ S, R^(1-ε) ≤ ((RenGraphNetTube.tubeAssigned P G t).card:ℝ))
    (hTsize : cT*R^(2*s-ε) ≤ (S.card:ℝ)) (hPsize : (P.card:ℝ) ≤ CP*R^(s+1+ε))
    (hPlate : ∀ p ∈ P, ∀ V : Submodule ℝ (RenKakeyaSpace d), Module.finrank ℝ V = m-1 →
      ∀ w : ℝ, δ ≤ w → w ≤ 1 →
      ((renPlateTubeBand S (fun t => t.physicalPerpAnchor (renBushStdFrame d) δ)
        (fun t => t.physicalAxis (renBushStdFrame d) δ)
        ((⌈2*(d:ℝ)*C⌉₊:ℝ)*δ) Vᗮ.orthogonalProjection
        (renBushPhysicalCenter (renBushStdFrame d) o δ p) w).card:ℝ) ≤
          A*δ^(-ε)*(S.card:ℝ)*w^κ)
    (hFar : 4*(C*δ) ≤ R^(-2*ε))
    (hNear : 3*(4*C+3)^d*(1+R^(-2*ε)/δ) ≤ R^(1-ε)/8)
    (hPlateScale : 2*(renPlateAbsoluteConstant d ⌈2*(d:ℝ)*C⌉₊ A*CP*(1+ε⁻¹)) ≤
      (1/(32*renBushPairConst d C))*cT/CP*R^ε)
    (hGram : (m.factorial:ℝ)*(m:ℝ)*
      (2*(8*(d:ℝ)*C*δ/(R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)))) ≤
      (R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)/2)^(2*m)/2)
    (hWeak : renWeakCVGraphBound d m (2*(d:ℝ)*(C+1)) η K) :
    let I := renBushInc P S (fun p t => (p,t)∈G)
    let P₀ := (renBushCenters P S (fun p t => (p,t)∈G)).card
    let cB := 1/(32*renBushPairConst d C)
    let CM := 2*renBushPairConst d C
    let cγ := ((1/2:ℝ)^m/2)^2
    let b := 2*(m:ℝ)*((d*(m+1):ℕ):ℝ)*renFurstPlateChoice (2*(d:ℝ))/κ
    let CK := K*cγ^(-((d*(m+1):ℕ):ℝ))
    ∃ M B V : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ 0 ≤ V ∧
      (S.card:ℝ)*R^(1-ε) ≤ I ∧
      M ≤ CM*(P.card:ℝ)*R^(-1+(1+2*(2*(d:ℝ)))*ε) ∧
      I ≤ 4*M*(P₀:ℝ) ∧
      cB*I^2*R^(-2*(2*(d:ℝ))*ε) ≤ B*(P.card:ℝ)*(S.card:ℝ) ∧
      (P₀:ℝ)*(B/2)^m ≤ V*(P.card:ℝ)^m ∧
      V ≤ CK*R^(η+b*ε)*M^((m:ℝ)/((m:ℝ)-1)) := by
  classical
  dsimp only
  let Q : ℝ := 2*(d:ℝ)
  let ρ := R^(-renFurstPlateChoice Q*ε/κ)
  let ℓ := R^(-2*ε)
  let Cpair := renBushPairConst d C
  let I := renBushInc P S (fun p t => (p,t)∈G)
  let Far := fun p q : Fin d → ℤ => ℓ ≤ ‖RenGraphNetTube.gridPoint o δ q-RenGraphNetTube.gridPoint o δ p‖
  let M := 2*Cpair*(P.card:ℝ)*R^(-1+(1+2*Q)*ε)
  let B := (1/(32*Cpair))*I^2*R^(-2*Q*ε)/((P.card:ℝ)*(S.card:ℝ))
  have hR : 0<R := by rw [hRN]; positivity
  have hR1 : 1≤R := by rw [hRN]; exact one_le_pow₀ (by norm_num)
  have hδ : 0<δ := by rw [hδeq]; positivity
  have hℓ : 0<ℓ := by dsimp [ℓ]; positivity
  have hℓ1 : ℓ≤1 := by dsimp [ℓ]; exact Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hCpair : 0<Cpair := renBushPairConst_pos d hd C hC
  have hp0 : 0<(P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
  have hs0 : 0<(S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hM : 0<M := by dsimp [M]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hI : (S.card:ℝ)*R^(1-ε) ≤ I := by
    change _ ≤ renBushInc P S (fun p t => (p,t)∈G)
    rw [renBushInc_cols]
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hTube
  have hpairPow : Cpair/ℓ^(2*d) = Cpair*R^(2*Q*ε) := by
    dsimp [ℓ,Q]
    rw [← Real.rpow_natCast (R^(-2*ε)) (2*d),← Real.rpow_mul hR.le,div_eq_mul_inv,← Real.rpow_neg hR.le]
    congr 1
    push_cast
    ring
  have hpair : ∀ p∈P, ∀ q∈P, Far p q →
      ((S.filter fun t => (p,t)∈G ∧ (q,t)∈G).card:ℝ) ≤ Cpair*R^(2*Q*ε) := by
    intro p hp q hq hFar'
    rw [← hpairPow]
    have hf : ℓ ≤ ‖RenGraphNetTube.gridPoint o δ p-RenGraphNetTube.gridPoint o δ q‖ :=
      by rw [norm_sub_rev]; exact hFar'
    apply RenGraphNetTube.hit_pair_card_real _ hδ hC hℓ hℓ1 zero_le_one
      (renBushGraph_coordinate_bound o δ p (hbound p hp)) hFar hf
    · intro t ht
      exact hCanon t (Finset.mem_filter.mp ht).1
    · intro t ht
      exact hSlope t (Finset.mem_filter.mp ht).1
    · intro t ht
      exact hHit p hp t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2.1
    · intro t ht
      exact hHit q hq t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2.2
  have hdeg : ∀ p ∈ P, ((RenGraphNetTube.pointBush S G p).card:ℝ) ≤ M := by
    intro p hp
    have hh := RenGraphNetTube.actual_bush_degree P S G o p hp hδ hC hℓ hℓ1 zero_le_one
      (Real.rpow_pos_of_pos hR _) hFar
      (by nlinarith [hNear,Real.rpow_nonneg hR.le (1-ε)])
      (fun q hq => renBushGraph_coordinate_bound o δ q (hbound q hq))
      hCanon hSlope hHit hTube
    apply hh.trans_eq
    change 2*(P.card:ℝ)*(Cpair/ℓ^(2*d))/R^(1-ε) = M
    rw [hpairPow]
    dsimp [M]
    calc
      _ = 2*Cpair*(P.card:ℝ)*(R^(2*Q*ε)/R^(1-ε)) := by ring
      _ = _ := by rw [← Real.rpow_sub hR]; congr 1; ring
  have hbase : I ≤ 4*M*((renBushCenters P S (fun p t => (p,t)∈G)).card:ℝ) := by
    exact (div_le_iff₀ (by positivity : 0<4*M)).mp
      (renBushCenters_card_lower P S (fun p t => (p,t)∈G) hP hS hM hdeg)
      |>.trans_eq (mul_comm _ _)
  have hnear' : ∀ p∈renBushCenters P S (fun p t => (p,t)∈G),
      ∀ t∈renBushTcut P S (fun p t => (p,t)∈G), (p,t)∈G →
        (((renBushPcut P S (fun p t => (p,t)∈G)).filter fun q => (q,t)∈G ∧ ¬Far p q).card:ℝ) ≤
          I/(8*(S.card:ℝ)) := by
    intro p hp t ht hpt
    apply (RenGraphNetTube.gridPoint_near_hit_card_real _ hδ hC hℓ.le o t p ?_ ?_).trans
      (hNear.trans ?_)
    · intro q hq
      exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hq).2.2)
    · intro q hq
      exact hHit q (renBushPcut_subset P S (fun p t => (p,t)∈G) (Finset.mem_filter.mp hq).1)
        t (renBushTcut_subset P S (fun p t => (p,t)∈G) ht) (Finset.mem_filter.mp hq).2.1
    · apply (le_div_iff₀ (by positivity : 0<8*(S.card:ℝ))).mpr
      calc
        _ = (S.card:ℝ)*R^(1-ε) := by ring
        _ ≤ _ := hI
  have hBcharge : (1/(32*Cpair))*I^2*R^(-2*Q*ε) = B*(P.card:ℝ)*(S.card:ℝ) := by
    dsimp [B]
    field_simp [hp0.ne',hs0.ne'] <;> ring
  have hBfar : ∀ p∈renBushCenters P S (fun p t => (p,t)∈G),
      B ≤ ((renBushFarUnion (renBushPcut P S (fun p t => (p,t)∈G))
        ((renBushTcut P S (fun p t => (p,t)∈G)).filter fun t => (p,t)∈G)
        (fun p t => (p,t)∈G) (Far p)).card:ℝ) := by
    intro p hp
    have hh := renBush_retained_far_lower P S (fun p t => (p,t)∈G) Far hP hS
      (show 0<Cpair*R^(2*Q*ε) by positivity) hnear' hpair p hp
    apply le_trans _ hh
    change B ≤ I^2/(32*(P.card:ℝ)*(S.card:ℝ)*(Cpair*R^(2*Q*ε)))
    dsimp [B]
    rw [show -2*Q*ε = -(2*Q*ε) by ring,Real.rpow_neg hR.le (2*Q*ε)]
    field_simp [hp0.ne',hs0.ne',hCpair.ne',(Real.rpow_pos_of_pos hR (2*Q*ε)).ne']
    <;> ring_nf <;> exact le_rfl
  have hBmin := renFurst_far_union_bound (q:=Q) hR hcT hCP
    (show 0≤1/(32*Cpair) by positivity) hB hTsize hI hPsize hBcharge.le
  have hplate' : ∀ p∈renBushCenters P S (fun p t => (p,t)∈G),
      ∀ V : Submodule ℝ (RenKakeyaSpace d), Module.finrank ℝ V = m-1 →
      (((renBushPcut P S (fun p t => (p,t)∈G)).filter (fun q =>
        ∃ u ∈ V, ‖renBushPhysicalCenter (renBushStdFrame d) o δ q -
          renBushPhysicalCenter (renBushStdFrame d) o δ p-u‖ < ρ)).card:ℝ) ≤ B/2 := by
    intro p hp V hV
    have hbad := renBushGraphPcut_mesh_selected (m:=m) P S G o N hRN hδeq hC hP hS hbound hHit
      A ε κ s CP hA hε hκ hκ1 hCP.le hChoose hI hPsize hPlate p
      (renBushPcut_subset P S (fun p t => (p,t)∈G) (renBushCenters_subset P S (fun p t => (p,t)∈G) hp))
      V hV
    let Cabs := renPlateAbsoluteConstant d ⌈2*(d:ℝ)*C⌉₊ A*CP*(1+ε⁻¹)
    let a := s+1-renFurstBushLoss Q*ε
    have hb : ((1/(32*Cpair))*cT/CP)*R^a ≤ B := hBmin
    change _ ≤ Cabs*R^(s+1-(renFurstBushLoss Q+1)*ε) at hbad
    rw [show s+1-(renFurstBushLoss Q+1)*ε=a-ε by dsimp [a]; ring] at hbad
    apply hbad.trans
    have hs := mul_le_mul_of_nonneg_right hPlateScale (Real.rpow_nonneg hR.le (a-ε))
    change 2*Cabs*R^(a-ε) ≤ ((1/(32*Cpair))*cT/CP)*R^ε*R^(a-ε) at hs
    rw [mul_assoc ((1/(32*Cpair))*cT/CP),← Real.rpow_add hR,show ε+(a-ε)=a by ring] at hs
    linarith
  have hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖renBushPhysicalCenter (renBushStdFrame d) o δ q-
      renBushPhysicalCenter (renBushStdFrame d) o δ p‖ ≤ 2 := by
    intro p hp q hq
    exact (norm_sub_le _ _).trans (by linarith [hbound p hp,hbound q hq])
  have hδ1 : δ≤1 := by rw [hδeq]; exact (inv_le_one₀ hR).mpr hR1
  have hρ1 : ρ≤1 := by
    dsimp [ρ,Q]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR1 (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold renFurstPlateChoice; positivity)) hε.le) hκ.le)
  obtain ⟨u,hu,V,hV,hcount,hKakeya⟩ := renBushGraphWeak_actual_freeze
    (renBushStdFrame d) o P S G Far hP hδ hδ1 hC hρ hB
      (by norm_num : (0:ℝ)<2) (by linarith) hM.le hK hm hd hdim
      hBfar hplate' hbound hdiam hHit hdeg hGram hWeak
  refine ⟨M,B,V.card,hM.le,hB,by positivity,hI,le_rfl,hbase,hBcharge.le,hcount,?_⟩
  let cγ := ((1/2:ℝ)^m/2)^2
  let D := ((d*(m+1):ℕ):ℝ)
  let b := 2*(m:ℝ)*D*renFurstPlateChoice Q/κ
  have hcγ : 0<cγ := by dsimp [cγ]; positivity
  have hγ : ((ρ/2)^m/2)^2 = cγ*R^(-2*(m:ℝ)*renFurstPlateChoice Q*ε/κ) := by
    have he : ρ^m = R^(-(m:ℝ)*renFurstPlateChoice Q*ε/κ) := by
      dsimp [ρ]
      rw [←Real.rpow_mul_natCast hR.le]
      congr 1
      ring
    calc
      _ = (ρ^m)^2*cγ := by dsimp [cγ]; simp only [div_pow,one_pow]; ring
      _ = _ := by
        rw [he,←Real.rpow_mul_natCast hR.le]
        norm_num
        rw [mul_comm]
        congr 2
        ring
  have hγpow : (((ρ/2)^m/2)^2)^(-D) = cγ^(-D)*R^(b*ε) := by
    rw [hγ,Real.mul_rpow hcγ.le (by positivity),←Real.rpow_mul hR.le]
    congr 2
    dsimp [b]
    ring
  have hδpow : δ^(-η)=R^η := by
    rw [hδeq,←Real.rpow_neg_one R,←Real.rpow_mul hR.le]
    congr 1
    ring
  calc
    _ ≤ _ := hKakeya
    _ = _ := by
      change K*(((ρ/2)^m/2)^2)^(-D)*δ^(-η)*M^((m:ℝ)/((m:ℝ)-1)) =
        K*cγ^(-D)*R^(η+b*ε)*M^((m:ℝ)/((m:ℝ)-1))
      rw [hγpow,hδpow,Real.rpow_add hR]
      ring

end
end Falconer
