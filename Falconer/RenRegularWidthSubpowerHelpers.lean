import Falconer.RenRegularCostFiveSubpower
import Falconer.RenIntermediatePayments
open Filter
namespace Falconer
noncomputable section

/-- A bounded positive factor between two subpower budgets inherits
the same uniform exponent; pointwise comparisons only need hold on
actual admissible inputs. -/
theorem ren_subpower_sandwich_inputs {ι:Type*} {f g h:ℕ→(ι→ℝ)→ℝ}
    (hf:renUniformSubpower f) (hh:renUniformSubpower h)
    (hbound:∀ n x,(∀ i,1≤x i)→f n x≤g n x ∧ g n x≤h n x) :
    renUniformSubpower g := by
  intro η hη
  obtain ⟨ε,hε,N,H⟩ := ren_subpower_pair hf hh η hη
  refine ⟨ε,hε,N,?_⟩
  intro n hn x hx
  obtain ⟨h₁,h₂⟩ := H n hn x hx
  obtain ⟨hl,hu⟩ := hbound n x (fun i=>(hx i).1)
  exact ⟨h₁.1.trans hl,hu.trans h₂.2⟩

local macro "ren_budget" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact ren_subpower_const _ (by positivity)
    | apply ren_subpower_input
    | apply ren_subpower_mul
    | apply ren_subpower_div
    | apply ren_subpower_inv
    | apply ren_subpower_add
    | apply ren_subpower_max
    | apply ren_subpower_pow
    | apply ren_subpower_rpow
    | apply ren_subpower_natceil
  )

theorem ren_subpower_pair_plate_width {ι:Type*} (d:ℕ)
    (B C:ℕ→(ι→ℝ)→ℝ)
    (hBC:∀ n x,(∀ i,1≤x i)→0≤B n x ∧ 0≤C n x)
    (hB:renUniformSubpower (fun n x=>B n x+1))
    (hC:renUniformSubpower (fun n x=>C n x+1)) :
    renUniformSubpower (fun n x=>renGraphPairPlateCost d (B n x) (C n x)) := by
  apply ren_subpower_sandwich_inputs (f:=fun _ _=>1)
    (h:=fun n x=>1+2*((d:ℝ)+1)*(2*(C n x+1)+1)+8*(B n x+1)*((d:ℝ)+1)*(C n x+1))
    (ren_subpower_const 1 (by norm_num))
  · ren_budget
  · intro n x hx
    obtain ⟨hBn,hCn⟩ := hBC n x hx
    unfold renGraphPairPlateCost
    rw [add_comm (1:ℝ) (B n x)]
    constructor
    · linarith [show 0≤2*(d:ℝ)*(2*C n x+1) by positivity,show 0≤8*(B n x+1)*d*C n x by positivity]
    · gcongr <;> linarith

theorem ren_subpower_pair_packing_width {ι:Type*} (d:ℕ)
    (C:ℕ→(ι→ℝ)→ℝ)
    (hC₀:∀ n x,(∀ i,1≤x i)→0≤C n x)
    (hC:renUniformSubpower (fun n x=>C n x+1)) :
    renUniformSubpower (fun n x=>renGraphPairPackingCost d (C n x)) := by
  apply ren_subpower_sandwich_inputs (f:=fun _ _=>1)
    (h:=fun n x=>1+((d:ℝ)+1)*((32*(C n x+1)+3)*(4*(C n x+1)+3))^(d-1)+
      ((d:ℝ)+1)*(7*(4*(C n x+1)+3))^(d-1)*(4*(C n x+1)+1)^(d-1))
    (ren_subpower_const 1 (by norm_num))
  · ren_budget
  · intro n x hx
    have hCn := hC₀ n x hx
    unfold renGraphPairPackingCost
    constructor
    · linarith [show 0≤(d:ℝ)*((32*C n x+3)*(4*C n x+3))^(d-1) by positivity,
        show 0≤(d:ℝ)*(7*(4*C n x+3))^(d-1)*(4*C n x+1)^(d-1) by positivity]
    · gcongr <;> linarith

theorem ren_subpower_graph_weak_width {ι:Type*} (d m:ℕ)
    (B C:ℕ→(ι→ℝ)→ℝ) (q t θ:ℝ)
    (hBC:∀ n x,(∀ i,1≤x i)→0≤B n x ∧ 0≤C n x)
    (hB:renUniformSubpower (fun n x=>B n x+1))
    (hC:renUniformSubpower (fun n x=>C n x+1))
    {Kp Kt:ℕ→(ι→ℝ)→ℝ} (hKp:renUniformSubpower Kp) (hKt:renUniformSubpower Kt) :
    renUniformSubpower (fun n x=>renGraphDualWeakCost d (m*n) (B n x) (C n x) (Kp n x) (Kt n x) q t θ) := by
  have hPair := ren_subpower_pair_plate_width d B C hBC hB hC
  have hPack := ren_subpower_pair_packing_width d C (fun n x hx=>(hBC n x hx).2) hC
  have hN : renUniformSubpower (fun n (_:ι→ℝ)=>((m*n+1:ℕ):ℝ)) := ren_subpower_depth_add m 1 (by norm_num)
  unfold renGraphDualWeakCost
  ren_budget

theorem ren_subpower_degree_base_width {ι:Type*} (d:ℕ)
    (C:ℕ→(ι→ℝ)→ℝ) (hC₀:∀ n x,(∀ i,1≤x i)→0≤C n x)
    (hC:renUniformSubpower (fun n x=>C n x+1)) :
    renUniformSubpower (fun n x=>max 1 (2*(d:ℝ)*(C n x+1))) := by
  apply ren_subpower_sandwich_inputs (f:=fun _ _=>1)
    (h:=fun n x=>max 1 (2*((d:ℝ)+1)*(C n x+1)))
    (ren_subpower_const 1 (by norm_num))
  · ren_budget
  · intro n x hx
    exact ⟨le_max_left _ _,max_le_max le_rfl
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) d]) (by linarith [hC₀ n x hx]))⟩

theorem ren_subpower_graph_degree_width {ι:Type*} (d:ℕ)
    (C:ℕ→(ι→ℝ)→ℝ) (q:ℝ) (hC₀:∀ n x,(∀ i,1≤x i)→0≤C n x)
    (hC:renUniformSubpower (fun n x=>C n x+1))
    {K:ℕ→(ι→ℝ)→ℝ} (hK:renUniformSubpower K) :
    renUniformSubpower (fun n x=>renGraphDegreeFloorCost d (C n x) (K n x) q) := by
  have h := ren_subpower_degree_base_width d C hC₀ hC
  unfold renGraphDegreeFloorCost
  ren_budget

theorem ren_subpower_axis_band_width {ι:Type*} (d:ℕ)
    (B C:ℕ→(ι→ℝ)→ℝ)
    (hBC:∀ n x,(∀ i,1≤x i)→0≤B n x ∧ 0≤C n x)
    (hB:renUniformSubpower (fun n x=>B n x+1))
    (hC:renUniformSubpower (fun n x=>C n x+1)) :
    renUniformSubpower (fun n x=>renGraphAxisBandCost d (B n x) (C n x)) := by
  apply ren_subpower_sandwich_inputs (f:=fun _ _=>1)
    (h:=fun n x=>1+(B n x+1)+2*((d:ℝ)+1)*(2*(C n x+1)+1))
    (ren_subpower_const 1 (by norm_num))
  · ren_budget
  · intro n x hx
    obtain ⟨hBn,hCn⟩ := hBC n x hx
    unfold renGraphAxisBandCost
    constructor
    · linarith [show 0≤2*(d:ℝ)*(2*C n x+1) by positivity]
    · gcongr <;> linarith

theorem ren_subpower_A0_width {ι:Type*} (d:ℕ)
    (B C:ℕ→(ι→ℝ)→ℝ)
    (hBC:∀ n x,(∀ i,1≤x i)→0≤B n x ∧ 0≤C n x)
    (hB:renUniformSubpower (fun n x=>B n x+1))
    (hC:renUniformSubpower (fun n x=>C n x+1)) :
    renUniformSubpower (fun n x=>1+2*(d:ℝ)*(C n x+1)+4*d+4*((d:ℝ)*(3*B n x+C n x))*d) := by
  apply ren_subpower_sandwich_inputs (f:=fun _ _=>1)
    (h:=fun n x=>1+2*((d:ℝ)+1)*(C n x+1)+4*((d:ℝ)+1)+
      4*(((d:ℝ)+1)*(3*(B n x+1)+(C n x+1)))*((d:ℝ)+1))
    (ren_subpower_const 1 (by norm_num))
  · ren_budget
  · intro n x hx
    obtain ⟨hBn,hCn⟩ := hBC n x hx
    constructor
    · linarith [show 0≤2*(d:ℝ)*(C n x+1) by positivity,show 0≤4*(d:ℝ) by positivity,
        show 0≤4*((d:ℝ)*(3*B n x+C n x))*d by positivity]
    · gcongr <;> linarith

theorem ren_subpower_A1_width {ι:Type*} (d:ℕ)
    (B C:ℕ→(ι→ℝ)→ℝ)
    (hBC:∀ n x,(∀ i,1≤x i)→0≤B n x ∧ 0≤C n x)
    (hB:renUniformSubpower (fun n x=>B n x+1))
    (hC:renUniformSubpower (fun n x=>C n x+1)) :
    renUniformSubpower (fun n x=>1+(d:ℝ)*(5+C n x)+
      (2*(d:ℝ)*(B n x+1)+(d:ℝ)*(3*B n x+C n x)+1)*(1+2*d)+d+2*d*(C n x+1)) := by
  apply ren_subpower_sandwich_inputs (f:=fun _ _=>1)
    (h:=fun n x=>1+((d:ℝ)+1)*(5+(C n x+1))+
      (2*((d:ℝ)+1)*(B n x+1)+((d:ℝ)+1)*(3*(B n x+1)+(C n x+1))+1)*(1+2*((d:ℝ)+1))+
      ((d:ℝ)+1)+2*((d:ℝ)+1)*(C n x+1))
    (ren_subpower_const 1 (by norm_num))
  · ren_budget
  · intro n x hx
    obtain ⟨hBn,hCn⟩ := hBC n x hx
    constructor
    · linarith [show 0≤(d:ℝ)*(5+C n x) by positivity,
        show 0≤(2*(d:ℝ)*(B n x+1)+(d:ℝ)*(3*B n x+C n x)+1)*(1+2*d) by positivity,
        show 0≤(d:ℝ) by positivity,show 0≤2*(d:ℝ)*(C n x+1) by positivity]
    · gcongr <;> linarith

theorem ren_subpower_parent_degree_width {ι:Type*} (d:ℕ)
    (B C:ℕ→(ι→ℝ)→ℝ) (q:ℝ)
    (hBC:∀ n x,(∀ i,1≤x i)→0≤B n x ∧ 0≤C n x)
    (hB:renUniformSubpower (fun n x=>B n x+1))
    (hC:renUniformSubpower (fun n x=>C n x+1))
    {K:ℕ→(ι→ℝ)→ℝ} (hK:renUniformSubpower K) :
    renUniformSubpower (fun n x=>renOriginalFineParentDegreeCost d (B n x) (C n x) (K n x) q) := by
  have hA := ren_subpower_A0_width d B C hBC hB hC
  let C' := fun n x=>C n x+B n x+5
  have hC'0 : ∀ n x,(∀ i,1≤x i)→0≤C' n x := by
    intro n x hx; obtain ⟨hBn,hCn⟩ := hBC n x hx; dsimp [C']; positivity
  have hC' : renUniformSubpower (fun n x=>C' n x+1) := by
    convert ren_subpower_add (ren_subpower_add hC hB) (ren_subpower_const 4 (by norm_num)) using 1
    funext n x
    dsimp [C']
    ring
  have hD := ren_subpower_degree_base_width d C' hC'0 hC'
  unfold renOriginalFineParentDegreeCost
  have hD' : renUniformSubpower (fun n x=>max 1 (2*(d:ℝ)*(C n x+B n x+6))) := by
    convert hD using 1
    funext n x
    dsimp [C']
    congr 2 <;> ring
  ren_budget
end
end Falconer
