import Falconer.RenGraphDualNice
import Falconer.RenActualGraphPlateTests

namespace Falconer
noncomputable section
open Classical Set Metric Finset Filter
open scoped InnerProductSpace BigOperators
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The physical tube really is contained in the plate around its own
unit axis, at its true thickness. -/
theorem renGraph_own_axis_plate
    (b : OrthonormalBasis (Fin d) ℝ E) (δ e r : ℝ)
    (t : RenGraphNetTube d) (her : e≤r) :
    renPlateTubeInside (t.physicalPerpAnchor b δ) (t.physicalAxis b δ) e
      (ℝ ∙ t.physicalAxis b δ)ᗮ.orthogonalProjection (t.physicalPerpAnchor b δ) r := by
  let a := t.physicalPerpAnchor b δ
  let v := t.physicalAxis b δ
  let W := ℝ ∙ v
  let L := Wᗮ.orthogonalProjection
  intro y hy
  obtain ⟨s,hs,hys⟩ := hy
  have hv : v ∈ W := Submodule.mem_span_singleton_self _
  have hLv : L v = 0 := Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero (W.le_orthogonal_orthogonal hv)
  have heq : L (y-a) = L (y-(a+s • v)) := by
    rw [map_sub,map_sub,map_add,map_smul,hLv,smul_zero,add_zero]
  change ‖L (y-a)‖≤r
  rw [heq]
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    Wᗮ.orthogonalProjection_norm_le (norm_nonneg _)).trans (by simpa using hys.trans her))

theorem renGraph_corner_grid_near
    (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d → ℝ) (δ B : ℝ)
    (p z : Fin d → ℤ)
    (hp : ‖renSampleCellCorner b o δ p‖≤B) (hz : ‖renSampleCellCorner b o δ z‖≤B) :
    ‖RenGraphNetTube.gridPoint o δ z-RenGraphNetTube.gridPoint o δ p‖≤2*B := by
  let x := renSampleCellCorner b o δ z
  let y := renSampleCellCorner b o δ p
  have hB : 0≤B := (norm_nonneg _).trans hp
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤2*B)).mpr
  intro i
  change ‖RenGraphNetTube.gridPoint o δ z i - RenGraphNetTube.gridPoint o δ p i‖ ≤ _
  have h := abs_real_inner_le_norm (b i) (x-y)
  rw [b.norm_eq_one,one_mul,← b.repr_apply_apply,map_sub] at h
  have hx : b.repr x i=RenGraphNetTube.gridPoint o δ z i := renGraphLift_coord b _ _
  have hy : b.repr y i=RenGraphNetTube.gridPoint o δ p i := renGraphLift_coord b _ _
  change |b.repr x i-b.repr y i|≤‖x-y‖ at h
  rw [hx,hy] at h
  rw [Real.norm_eq_abs]
  exact h.trans ((norm_sub_le x y).trans (by linarith))

/-- Actual total incidence upper bound for any bounded graph family,
with no assumed cap incidence estimate. -/
theorem renGraph_incidence_upper
    (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d → ℝ) (δ B C : ℝ)
    (hδ : 0<δ) (hB : 0≤B) (hC : 0≤C)
    (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ) (hP : P.Nonempty)
    (hbound : ∀ p∈P, ‖renSampleCellCorner b o δ p‖≤B)
    (hhit : ∀ p∈P, F p⊆T ∧ (F p).card=D ∧
      ∀ t∈F p, t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)) :
    (P.card:ℝ)*D ≤ 3*(4*C+3)^d*(1+2*B/δ)*T.card := by
  obtain ⟨a,ha⟩ := hP
  have hcol (t : RenGraphNetTube d) :
      ((P.filter fun p => t∈F p).card:ℝ)≤3*(4*C+3)^d*(1+2*B/δ) := by
    apply RenGraphNetTube.gridPoint_near_hit_card_real _ hδ hC (by positivity) o t a
    · intro z hz
      exact renGraph_corner_grid_near b o δ B a z (hbound a ha) (hbound z (Finset.mem_filter.mp hz).1)
    · intro z hz
      exact (hhit z (Finset.mem_filter.mp hz).1).2.2 t (Finset.mem_filter.mp hz).2
  have hcount : P.card*D = ∑ t ∈ T, (P.filter fun p => t∈F p).card := by
    calc
      _ = ∑ p∈P, (F p).card := by rw [show ∑ p∈P, (F p).card=∑ _p∈P,D from Finset.sum_congr rfl (fun p hp => (hhit p hp).2.1)]; simp
      _ = ∑ p∈P, ∑ t∈T, if t∈F p then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← Finset.sum_filter]
        have he : T.filter (fun t => t∈F p)=F p := by ext t; simp only [Finset.mem_filter]; exact ⟨And.right,fun ht => ⟨(hhit p hp).1 ht,ht⟩⟩
        rw [he]
        simp
      _ = _ := by rw [Finset.sum_comm]; simp [←Finset.sum_filter]
  calc
    _ = ∑ t∈T, ((P.filter fun p => t∈F p).card:ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ _t∈T, 3*(4*C+3)^d*(1+2*B/δ) := Finset.sum_le_sum fun t _ => hcol t
    _ = _ := by simp; ring

/-- Direct actual geometric cardinality of a nonempty nice point family,
without assuming a separate global size normalization. -/
theorem renGraph_point_card_lower
    (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d → ℝ) {δ : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (P : Finset (Fin d → ℤ))
    (hP : P.Nonempty) (K t : ℝ)
    (hpoint : ∀ c r, δ≤r → r≤1 →
      (renGraphPointCubeCount b o δ P c r:ℝ)≤K*P.card*r^t) :
    1≤K*P.card*δ^t := by
  obtain ⟨p,hp⟩ := hP
  let c := RenGraphNetTube.gridPoint o δ p
  have hc : p∈P.filter (fun z => (renPhysicalCell b o δ z∩
      {x | ∀ i, c i≤b.repr x i ∧ b.repr x i<c i+δ}).Nonempty) := by
    refine Finset.mem_filter.mpr ⟨hp,renSampleCellCorner b o δ p,?_ ,?_⟩
    · apply (renPhysicalCell_iff b o hδ p _).mpr
      intro i
      have he := renGraphLift_coord b c i
      exact ⟨by exact he.ge,by change b.repr (renGraphLift b c) i < _; rw [he]; linarith⟩
    · intro i
      have he := renGraphLift_coord b c i
      exact ⟨he.ge,by change b.repr (renGraphLift b c) i < _; rw [he]; linarith⟩
  have hcount : 1≤(renGraphPointCubeCount b o δ P c δ:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨p,hc⟩
  exact hcount.trans (hpoint c δ le_rfl hδ1)

theorem renGraph_degree_lower
    (b : OrthonormalBasis (Fin d) ℝ E) (δ e r K q : ℝ)
    (hδr : δ≤r) (hr : r≤1) (her : e≤r)
    (F : Finset (RenGraphNetTube d)) (hF : F.Nonempty)
    (hplat : ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=1 →
       ∀ s, δ≤s → s≤1 →
       ((renGraphLocalPlateTest b δ e c W s F).card:ℝ)≤K*F.card*s^q) :
    1≤K*F.card*r^q := by
  obtain ⟨t,ht⟩ := hF
  let v := t.physicalAxis b δ
  let a := t.physicalPerpAnchor b δ
  let W := ℝ ∙ v
  have hv : ‖v‖=1 := t.physicalAxis_unit b δ
  have hv0 : v≠0 := by intro H; simp [H] at hv
  have hW : Module.finrank ℝ W=1 := finrank_span_singleton hv0
  have hmem : t∈renGraphLocalPlateTest b δ e a W r F := by
    exact Finset.mem_filter.mpr ⟨ht,renGraph_own_axis_plate b δ e r t her⟩
  have hc : 1≤((renGraphLocalPlateTest b δ e a W r F).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨t,hmem⟩
  exact hc.trans (hplat a W hW r hδr hr)

set_option maxHeartbeats 800000 in
/-- A rigorous unconditional portion of dual Ren 1.8. In the parameter
range t>q+1 there is already enough gain by elementary incidence,
including for the exact canonical graph tags and their original cells.
The hard range t≤q+1 is not claimed here. -/
theorem renGraph_dual_nice_high_dimension
    (b : OrthonormalBasis (Fin d) ℝ E) (M : ℕ)
    (q t κ ε B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hε : 0<ε) (hgain : 0<t-q-1-3*ε) :
    ∃ N₀ : ℕ, ∀ N≥N₀, renGraphDualNiceLowerAt b N M q t κ ε B C := by
  let A := max 1 (2*(d:ℝ)*(C+1))
  let K := 3*(4*C+3)^d*(1+2*B)
  let g := t-q-1-3*ε
  have hA1 : 1≤A := le_max_left _ _
  have hA0 : 0<A := by linarith
  have hK0 : 0<K := by dsimp [K]; positivity
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.mp (hpow.eventually_ge_atTop A)
  obtain ⟨N₂,hN₂⟩ := Filter.eventually_atTop.mp
    (hpow.eventually ((tendsto_rpow_atTop hgain).eventually_ge_atTop (A^q*K)))
  refine ⟨max N₁ N₂,?_⟩
  intro N hN
  let R : ℝ := (2:ℝ)^N
  let δ := renDepthRadius N
  have hδ : 0<δ := renDepthRadius_pos N
  have hR1 : 1≤R := one_le_pow₀ (by norm_num)
  have hR : 0<R := by linarith
  have hinv : δ⁻¹=R := renDepthRadius_inv_pow N
  have hδR : δ=R⁻¹ := by rw [← hinv,inv_inv]
  have hδ1 : δ≤1 := by rw [hδR]; exact inv_le_one_of_one_le₀ hR1
  have hAr : A≤R := hN₁ N ((le_max_left _ _).trans hN)
  have hbig : A^q*K≤R^g := hN₂ N ((le_max_right _ _).trans hN)
  have hr : A*δ≤1 := by rw [hδR,← div_eq_mul_inv]; exact (div_le_one hR).mpr hAr
  have hδr : δ≤A*δ := by simpa using mul_le_mul_of_nonneg_right hA1 hδ.le
  have he : (2*(d:ℝ)*(C+1))*δ≤A*δ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  intro o P T F D hP hD hbound hcanon hhit hpoint hplate1 hplateM
  have hP' := hP
  obtain ⟨p,hp⟩ := hP'
  have hFp : (F p).Nonempty := Finset.card_pos.mp (by rw [(hhit p hp).2.1]; exact hD)
  have hpl := renGraph_point_card_lower b o hδ hδ1 P hP (R^ε) t hpoint
  have hdeg := renGraph_degree_lower b δ ((2*(d:ℝ)*(C+1))*δ) (A*δ) (R^ε) q
    hδr hr he (F p) hFp (by
      intro c W hW s hs hs1
      rw [(hhit p hp).2.1]
      exact hplate1 p hp c W hW s hs hs1)
  rw [(hhit p hp).2.1] at hdeg
  change 1≤R^ε*(P.card:ℝ)*δ^t at hpl
  change 1≤R^ε*(D:ℝ)*(A*δ)^q at hdeg
  have hPpow : R^(t-ε)≤(P.card:ℝ) := by
    have h' := mul_le_mul_of_nonneg_left hpl (Real.rpow_nonneg hR.le (t-ε))
    rw [mul_one,hδR,Real.inv_rpow hR.le,← Real.rpow_neg hR.le] at h'
    calc
      _ ≤ R^(t-ε)*(R^ε*P.card*R^(-t)) := h'
      _ = _ := by
        rw [show R^(t-ε)*(R^ε*P.card*R^(-t))=(P.card:ℝ)*(R^(t-ε)*R^ε*R^(-t)) by ring]
        rw [← Real.rpow_add hR,←Real.rpow_add hR,show t-ε+ε + -t=0 by ring,Real.rpow_zero,mul_one]
  have hDpow : R^(q-ε)≤A^q*(D:ℝ) := by
    have h' := mul_le_mul_of_nonneg_left hdeg (Real.rpow_nonneg hR.le (q-ε))
    rw [mul_one,Real.mul_rpow hA0.le hδ.le,hδR,Real.inv_rpow hR.le,← Real.rpow_neg hR.le] at h'
    calc
      _ ≤ R^(q-ε)*(R^ε*D*(A^q*R^(-q))) := h'
      _ = _ := by
        rw [show R^(q-ε)*(R^ε*D*(A^q*R^(-q)))=A^q*(D:ℝ)*(R^(q-ε)*R^ε*R^(-q)) by ring]
        rw [← Real.rpow_add hR,←Real.rpow_add hR,show q-ε+ε + -q=0 by ring,Real.rpow_zero,mul_one]
  have hI := renGraph_incidence_upper b o δ B C hδ hB hC P T F D hP hbound hhit
  have hI' : (P.card:ℝ)*D ≤ K*R*T.card := by
    calc
      _ ≤ _ := hI
      _ ≤ 3*(4*C+3)^d*((1+2*B)*R)*T.card := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_eq_mul_inv,hinv]
        nlinarith
      _ = _ := by dsimp [K]; ring
  have hprod : R^(t+q-2*ε) ≤ A^q*K*R*T.card := by
    calc
      _ = R^(t-ε)*R^(q-ε) := by rw [←Real.rpow_add hR,show t-ε+(q-ε)=t+q-2*ε by ring]
      _ ≤ (P.card:ℝ)*(A^q*D) := mul_le_mul hPpow hDpow (Real.rpow_nonneg hR.le _) (Nat.cast_nonneg _)
      _ = A^q*((P.card:ℝ)*D) := by ring
      _ ≤ A^q*(K*R*T.card) := mul_le_mul_of_nonneg_left hI' (Real.rpow_nonneg hA0.le _)
      _ = _ := by ring
  have hprod' : R^(t+q-2*ε) ≤ R^g*R*T.card := by
    exact hprod.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbig hR.le) (Nat.cast_nonneg _))
  have hfactor : R^(t+q-2*ε) = (R^g*R)*R^(2*q+ε) := by
    calc
      _ = R^(g+1+(2*q+ε)) := by congr 1; dsimp [g]; ring
      _ = _ := by rw [Real.rpow_add hR,Real.rpow_add hR,Real.rpow_one]
  rw [hfactor] at hprod'
  exact le_of_mul_le_mul_left hprod' (by positivity)

end
end Falconer
