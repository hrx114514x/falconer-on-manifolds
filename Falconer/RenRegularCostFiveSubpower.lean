import Falconer.RenRegularCostSubpowerHelpers
import Falconer.RenGraphRegularActualProduct

namespace Falconer
noncomputable section

/-- Exact original nine loss factors: Kp, Kr, Kt, KtM, U and
the four actual original finite-cardinality logarithms. -/
def renRegularCostsFromLosses (d n k : ℕ) (B C q t κ β : ℝ) (x : Fin 9→ℝ) : RenRegularProductCosts :=
  renRegularProductCosts d n k B C q t κ β (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)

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
  )

set_option maxHeartbeats 1400000 in
/-- Uniform polynomial/subpower control of the exact normalized
regular product costs. No exponents are dropped from any of the
actual weak, saturation, or projection energy constants. -/
theorem renRegularCost_five_subpower
    (d k : ℕ) (B C q t κ β : ℝ)
    (hB : 0≤B) (hC : 0≤C) :
    renUniformSubpower (fun n x=>(renRegularCostsFromLosses d n k B C q t κ β x).Ky) ∧
    renUniformSubpower (fun n x=>(renRegularCostsFromLosses d n k B C q t κ β x).Kx) ∧
    renUniformSubpower (fun n x=>(renRegularCostsFromLosses d n k B C q t κ β x).ax) ∧
    renUniformSubpower (fun n x=>(renRegularCostsFromLosses d n k B C q t κ β x).aD) ∧
    renUniformSubpower (fun n x=>(renRegularCostsFromLosses d n k B C q t κ β x).bT) := by
  let Kp := fun (_:ℕ) (x:Fin 9→ℝ)=>x 0
  let Kr := fun (_:ℕ) (x:Fin 9→ℝ)=>x 1
  let Kt := fun (_:ℕ) (x:Fin 9→ℝ)=>x 2
  let KtM := fun (_:ℕ) (x:Fin 9→ℝ)=>x 3
  let U := fun (_:ℕ) (x:Fin 9→ℝ)=>x 4
  let Jp := fun (_:ℕ) (x:Fin 9→ℝ)=>x 5
  let J₀ := fun (_:ℕ) (x:Fin 9→ℝ)=>x 6
  let J₁ := fun (_:ℕ) (x:Fin 9→ℝ)=>x 7
  let Jf := fun (_:ℕ) (x:Fin 9→ℝ)=>x 8
  have hKp : renUniformSubpower Kp := ren_subpower_input 0
  have hKr : renUniformSubpower Kr := ren_subpower_input 1
  have hKt : renUniformSubpower Kt := ren_subpower_input 2
  have hKtM : renUniformSubpower KtM := ren_subpower_input 3
  have hU : renUniformSubpower U := ren_subpower_input 4
  have hJp : renUniformSubpower Jp := ren_subpower_input 5
  have hJ₀ : renUniformSubpower J₀ := ren_subpower_input 6
  have hJ₁ : renUniformSubpower J₁ := ren_subpower_input 7
  have hJf : renUniformSubpower Jf := ren_subpower_input 8
  let Bc := fun n=>B+d*renDepthRadius n
  let Cc := C+B+5
  let A₀ := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
  let A₁ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
  have hBc (n : ℕ) : 0≤Bc n ∧ Bc n≤B+d := by
    have hδ : 0≤renDepthRadius n := (renDepthRadius_pos n).le
    have hδ1 : renDepthRadius n≤1 := by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨by positivity,?_⟩
    dsimp [Bc]
    linarith [mul_le_mul_of_nonneg_left hδ1 (Nat.cast_nonneg (α:=ℝ) d)]
  have hCc : 0≤Cc := by dsimp [Cc]; positivity
  have hA₀ : 0<A₀ := by dsimp [A₀]; positivity
  have hA₁ : 0<A₁ := by dsimp [A₁]; positivity
  let Kpf := fun n x=>Jp n x*Kp n x
  let Kpc := fun n x=>2*Jp n x*(J₀ n x)^2*Kp n x*3^t
  let Kpz := fun n x=>32*Jp n x*(J₀ n x)^5*J₁ n x*Kp n x*Kr n x
  let Ktc := fun n x=>8*J₀ n x*J₁ n x*Kt n x*A₀^q
  let KtcM := fun n x=>8*J₀ n x*J₁ n x*KtM n x*A₀^κ
  let Ktz := fun n x=>64*(J₀ n x)^3*J₁ n x*Kt n x*A₁^q
  let L := fun n x=>512*(J₀ n x)^3*J₁ n x
  let H₀ := fun n x=>16*(J₀ n x)^2*J₁ n x
  let θ := ((d-1:ℕ)-t)/((d-1:ℕ)-q)
  let γ := 1-θ
  have hKpf : renUniformSubpower Kpf := by dsimp only [Kpf]; ren_budget
  have hKpc : renUniformSubpower Kpc := by dsimp only [Kpc]; ren_budget
  have hKpz : renUniformSubpower Kpz := by dsimp only [Kpz]; ren_budget
  have hKtc : renUniformSubpower Ktc := by dsimp only [Ktc]; ren_budget
  have hKtcM : renUniformSubpower KtcM := by dsimp only [KtcM]; ren_budget
  have hKtz : renUniformSubpower Ktz := by dsimp only [Ktz]; ren_budget
  have hL : renUniformSubpower L := by dsimp only [L]; ren_budget
  have hH₀ : renUniformSubpower H₀ := by dsimp only [H₀]; ren_budget
  let Wf := fun n x=>renGraphDualWeakCost d (2*n) B C (Kpf n x) (Kt n x) q t θ
  let Wc := fun n x=>renGraphDualWeakCost d n (Bc n) Cc (Kpc n x) (Ktc n x) q t θ
  let Wz := fun n x=>renGraphDualWeakCost d n d (C+2) (Kpz n x) (Ktz n x) q t θ
  have hWf : renUniformSubpower Wf := ren_subpower_graph_weak_cost d 2 (fun _=>B) B C q t θ hC
    (fun _=>⟨hB,le_rfl⟩) hKpf hKt
  have hWc : renUniformSubpower Wc := by
    simpa only [one_mul] using ren_subpower_graph_weak_cost d 1 Bc (B+d) Cc q t θ hCc hBc hKpc hKtc
  have hWz : renUniformSubpower Wz := by
    simpa only [one_mul] using ren_subpower_graph_weak_cost d 1 (fun _=>(d:ℝ)) d (C+2) q t θ
      (by positivity) (fun _=>⟨Nat.cast_nonneg _,le_rfl⟩) hKpz hKtz
  let af := fun n x=>renGraphDegreeFloorCost d C (Kt n x) q
  let ac := fun n x=>renGraphDegreeFloorCost d Cc (Ktc n x) q
  let az := fun n x=>renGraphDegreeFloorCost d (C+2) (Ktz n x) q
  have haf : renUniformSubpower af := ren_subpower_graph_degree_floor d C q hKt
  have hac : renUniformSubpower ac := ren_subpower_graph_degree_floor d Cc q hKtc
  have haz : renUniformSubpower az := ren_subpower_graph_degree_floor d (C+2) q hKtz
  let bd := fun n x=>(Wf n x*U n x)^(1/γ)
  let bc := fun n x=>(Wc n x*Wz n x*L n x*U n x*(az n x)^(-γ))^(1/γ)
  let aT := fun n x=>(ac n x)^(1+γ)/Wc n x
  let bT := fun n x=>Wz n x*L n x*U n x*(az n x)^(-γ)*bc n x
  have hbd : renUniformSubpower bd := by dsimp only [bd]; ren_budget
  have hbc : renUniformSubpower bc := by dsimp only [bc]; ren_budget
  have haT : renUniformSubpower aT := by dsimp only [aT]; ren_budget
  have hbT : renUniformSubpower bT := by dsimp only [bT]; ren_budget
  let M₀ := fun n x=>Ktc n x*(renGraphPairPlateCost d (Bc n) Cc)^q*((1+(n+1:ℕ)*2^t)*(Kpc n x*4^t))
  let L₀ : ℝ := ((2*⌈2*Cc⌉₊+1)^(d-1):ℕ)
  let R := max 1 (2*(d:ℝ))
  let A := fun n=>renGraphAxisBandCost d (Bc n) Cc
  let Kl := fun n x=>2*Jp n x*Kp n x*Kr n x
  have hKl : renUniformSubpower Kl := by dsimp only [Kl]; ren_budget
  have hL₀ : 0<L₀ := by unfold L₀; positivity
  have hR : 0<R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA : renUniformSubpower (fun n (_:Fin 9→ℝ)=>A n) := by
    apply ren_subpower_uniform_bounds _ 1 (renGraphAxisBandCost d (B+d) Cc) (by norm_num)
    intro n x
    obtain ⟨hlo,hhi⟩ := hBc n
    unfold A renGraphAxisBandCost
    constructor
    · linarith [show 0≤2*(d:ℝ)*(2*Cc+1) by positivity]
    · linarith
  have hPair : renUniformSubpower (fun n (_:Fin 9→ℝ)=>renGraphPairPlateCost d (Bc n) Cc) :=
    ren_subpower_pair_plate_cost d (B+d) Cc hCc Bc hBc
  have hN : renUniformSubpower (fun n (_:Fin 9→ℝ)=>((n+1:ℕ):ℝ)) := by
    simpa only [one_mul] using (ren_subpower_depth_add (ι:=Fin 9) 1 1 (by norm_num))
  have hM₀ : renUniformSubpower M₀ := by dsimp only [M₀]; ren_budget
  let Cq := fun n x=>(1+(n+1:ℕ)*2^q)^2*(Kl n x*4^t)*(Ktc n x*(A n)^q)
  let Cp := fun n x=>(2*R+1)^k*2^t*(Kl n x*4^t)
  let Cβ := fun n x=>(1+(n+1:ℕ)*2^β)^(k+2)*(Cp n x)^(k+1)*(KtcM n x*(A n)^κ)
  let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
  let Lf := fun n x=>renOriginalFineParentDegreeCost d B C (Kt n x) q
  let a₀ := fun n x=>1/(2*H₀ n x*Lf n x*bc n x)
  let κ' := (β/2)/((k+2:ℕ):ℝ)
  let Kq := fun n x=>(16*Cq n x/(a₀ n x)^2)*2^q
  let Kκ := fun n x=>max 1 (((4*Cβ n x*(2/a₀ n x)^(k+2))*H^β)^(1/((k+2:ℕ):ℝ)))
  have hCq : renUniformSubpower Cq := by dsimp only [Cq]; ren_budget
  have hCp : renUniformSubpower Cp := by dsimp only [Cp]; ren_budget
  have hCβ : renUniformSubpower Cβ := by dsimp only [Cβ]; ren_budget
  have hH : 0<H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLf : renUniformSubpower Lf := ren_subpower_graph_parent_degree d B C q hB hC hKt
  have ha₀ : renUniformSubpower a₀ := ren_subpower_div (ren_subpower_const 1 (by norm_num))
    (ren_subpower_mul (ren_subpower_mul (ren_subpower_mul (ren_subpower_const 2 (by norm_num)) hH₀) hLf) hbc)
  have hKq : renUniformSubpower Kq := ren_subpower_mul (ren_subpower_div
    (ren_subpower_mul (ren_subpower_const 16 (by norm_num)) hCq) (ren_subpower_pow ha₀ 2))
    (ren_subpower_const _ (by positivity))
  have hKκ : renUniformSubpower Kκ := ren_subpower_max (ren_subpower_const 1 (by norm_num))
    (ren_subpower_rpow (ren_subpower_mul (ren_subpower_mul (ren_subpower_mul (ren_subpower_const 4 (by norm_num)) hCβ)
      (ren_subpower_pow (ren_subpower_div (ren_subpower_const 2 (by norm_num)) ha₀) (k+2)))
      (ren_subpower_const _ (by positivity))) (1/((k+2:ℕ):ℝ)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · change renUniformSubpower (fun n x=>32768*(M₀ n x)^2*((bT n x)/(ac n x))^2*L₀*(4*Cc+4)^(t-q))
    exact ren_subpower_mul (ren_subpower_mul (ren_subpower_mul (ren_subpower_mul
      (ren_subpower_const 32768 (by norm_num)) (ren_subpower_pow hM₀ 2)) (ren_subpower_pow (ren_subpower_div hbT hac) 2))
      (ren_subpower_const _ hL₀)) (ren_subpower_const _ (by positivity))
  · change renUniformSubpower (fun n x=>2*Jf n x*Kκ n x*((d:ℝ)+1)^κ')
    exact ren_subpower_mul (ren_subpower_mul (ren_subpower_mul (ren_subpower_const 2 (by norm_num)) hJf) hKκ)
      (ren_subpower_const _ (by positivity))
  · change renUniformSubpower (fun n x=>1/(Kq n x*(max 1 (d:ℝ))^q*Jf n x))
    exact ren_subpower_div (ren_subpower_const 1 (by norm_num)) (ren_subpower_mul
      (ren_subpower_mul hKq (ren_subpower_const _ (by positivity))) hJf)
  · change renUniformSubpower (fun n x=>af n x/(2*H₀ n x*bc n x))
    exact ren_subpower_div haf (ren_subpower_mul (ren_subpower_mul (ren_subpower_const 2 (by norm_num)) hH₀) hbc)
  · change renUniformSubpower (fun n x=>2*U n x*bd n x/aT n x)
    exact ren_subpower_div (ren_subpower_mul (ren_subpower_mul (ren_subpower_const 2 (by norm_num)) hU) hbd) haT

end
end Falconer
