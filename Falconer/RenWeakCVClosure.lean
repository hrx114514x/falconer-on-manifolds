import Falconer.RenFurstGramClosure

namespace Falconer
noncomputable section
open Filter
set_option maxHeartbeats 2000000

/-- Every condition-number loss in the elementary counting estimate
costs another fixed multiple of ε. The nonendpoint loss η is
chosen independently, before the maximum graph scale. -/
def renFurstWeakLoss (m q κ b : ℝ) : ℝ :=
  renFurstDegreeLoss q*m/(m-1)+b

theorem renFurst_choose_weak {m q κ s b η : ℝ}
    (hm : 2 ≤ m) (hq : 0 ≤ q) (hκ : 0 < κ) (hb : 0 ≤ b)
    (hη : 0 < η) (hηsmall : η  <  renFurstGap m s) :
    ∃ ε>0, ε < 1/4 ∧ (2*m+1)*renFurstPlateChoice q*ε/κ < 1 ∧
      (renFurstTupleLoss m q+renFurstWeakLoss m q κ b)*ε+η  <  renFurstGap m s := by
  have hm0 : 0 < m-1 := by linarith
  have hp : 0 < renFurstPlateChoice q := by unfold renFurstPlateChoice; positivity
  have hl : 0 < renFurstTupleLoss m q+renFurstWeakLoss m q κ b := by
    unfold renFurstTupleLoss renFurstBushLoss renFurstWeakLoss renFurstDegreeLoss
    positivity
  let L := renFurstTupleLoss m q+renFurstWeakLoss m q κ b
  let ε := min (1/8:ℝ) (min (κ/(2*((2*m+1)*renFurstPlateChoice q)))
    ((renFurstGap m s-η)/(2*L)))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (div_pos (sub_pos.mpr hηsmall) (by dsimp [L]; positivity)))
  have hε1 : ε ≤ 1/8 := min_le_left _ _
  have hε2 : ε ≤ κ/(2*((2*m+1)*renFurstPlateChoice q)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (renFurstGap m s-η)/(2*L) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,by linarith,?_,?_⟩
  · have H := (le_div_iff₀ (show 0 < 2*((2*m+1)*renFurstPlateChoice q) by positivity)).mp hε2
    apply (div_lt_iff₀ hκ).mpr
    nlinarith
  · have H := (le_div_iff₀ (show 0 < 2*L by dsimp [L]; positivity)).mp hε3
    change L*ε+η  <  _
    nlinarith

theorem renFurstWeak_close {q κ s cT CP CM cB CK b η : ℝ} (m : ℕ)
    (hm : 2 ≤ m) (hq : 0 ≤ q) (hκ : 0 < κ) (hb : 0 ≤ b)
    (hη : 0 < η) (hηsmall : η  <  renFurstGap m s)
    (hcT : 0 < cT) (hCP : 0 < CP) (hCM : 0 < CM)
    (hcB : 0 < cB) (hCK : 0 ≤ CK) :
    ∃ ε>0, ε < 1/4 ∧
      (2*(m:ℝ)+1)*renFurstPlateChoice q*ε/κ < 1 ∧
      (∀ᶠ R : ℝ in atTop, ∀ T I P M P0 B v : ℝ,
        0 ≤ P → 0 ≤ P0 → 0 ≤ B → 0 ≤ v → 0 ≤ M →
        cT*R^(2*s-ε)  ≤  T → T*R^(1-ε)  ≤  I →
        P  ≤  CP*R^(s+1+ε) →
        M  ≤  CM*P*R^(-1+(1+2*q)*ε) →
        I  ≤  4*M*P0 →
        cB*I^2*R^(-2*q*ε)  ≤  B*P*T →
        P0*(B/2)^m  ≤  v*P^m →
        v  ≤  CK*R^(η+b*ε)*M^((m:ℝ)/((m:ℝ)-1)) →
        False) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ)-1 := by linarith
  obtain ⟨ε,hε,hε1,hGram,hgap⟩ := renFurst_choose_weak hm' hq hκ hb hη hηsmall
  let DM := CM*CP
  let b0 := cT/(4*DM)
  let b1 := cB*cT/CP
  let c := b0*(b1/2)^m/CP^m
  let C := CK*DM^((m:ℝ)/((m:ℝ)-1))
  let lo := s+1-renFurstTupleLoss m q*ε
  let hi := s*(m:ℝ)/((m:ℝ)-1)+renFurstWeakLoss m q κ b*ε+η
  have hDM : 0 < DM := by dsimp [DM]; positivity
  have hb0 : 0 < b0 := by dsimp [b0]; positivity
  have hb1 : 0 < b1 := by dsimp [b1]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hgap' : 0 < lo-hi := by
    unfold lo hi
    unfold renFurstGap at hgap
    nlinarith
  refine ⟨ε,hε,hε1,hGram,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hgap').eventually_gt_atTop (C/c)] with R hR hlarge
  intro T I P M P0 B v hP0 hP00 hB0 hv hM0 hT hI hP hM hbase hbush hcount hk
  have hR0 : 0 < R := by linarith
  have hM' := renFurst_degree_bound hR0 hCP.le hCM.le hP hM
  have hbase' := renFurst_base_bound hR0 hcT hDM hP00 hT hI hM' hbase
  have hbush' := renFurst_far_union_bound hR0 hcT hCP hcB.le hB0 hT hI hP hbush
  have hlo : c*R^lo ≤ v :=
    renFurst_tuple_bound m hR0 hCP hb0.le hb1.le hP0 hv hP hbase' hbush' hcount
  have hhi : v ≤ C*R^hi := by
    calc
      _  ≤  _ := hk
      _  ≤  CK*R^(η+b*ε)*(DM*R^(s+renFurstDegreeLoss q*ε))^((m:ℝ)/((m:ℝ)-1)) := by gcongr
      _ = _ := by
        rw [Real.mul_rpow hDM.le (Real.rpow_nonneg hR0.le _),← Real.rpow_mul hR0.le]
        dsimp [C,hi,renFurstWeakLoss]
        calc
          _ = CK*DM^((m:ℝ)/((m:ℝ)-1))*
              (R^(η+b*ε)*R^((s+renFurstDegreeLoss q*ε)*((m:ℝ)/((m:ℝ)-1)))) := by ring
          _ = _ := by
            rw [← Real.rpow_add hR0]
            congr 2
            ring
  have hstrict : C*R^hi < c*R^lo := by
    have H := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hlarge) (Real.rpow_pos_of_pos hR0 hi)
    calc
      _  <  R^(lo-hi)*c*R^hi := H
      _ = c*(R^(lo-hi)*R^hi) := by ring
      _ = _ := by rw [←Real.rpow_add hR0,sub_add_cancel]
  exact (not_lt_of_ge (hlo.trans hhi)) hstrict

end
end Falconer
