import Falconer.RenFurstGramSlack

namespace Falconer
noncomputable section
open Filter

theorem renFurst_close_gram {q κ s cT CP CM cB cΔ CK : ℝ} (m : ℕ)
    (hm : 2 ≤ m) (hq : 0 ≤ q) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hs : 0 ≤ s) (hs' : s < (m:ℝ)-1)
    (hcT : 0 < cT) (hCP : 0 < CP) (hCM : 0 < CM)
    (hcB : 0 < cB) (hcΔ : 0 < cΔ) (hCK : 0 ≤ CK) :
    ∃ ε > (0:ℝ), ε < 1/4 ∧
      (2*(m:ℝ)+1)*renFurstPlateChoice q*ε/κ < 1 ∧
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
  obtain ⟨ε,hε,hε1,hwedge,hgap⟩ := renFurst_choose_epsilon_gram hm' hq hκ hκ1 hs hs'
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
  refine ⟨ε,hε,hε1,hwedge,?_⟩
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
