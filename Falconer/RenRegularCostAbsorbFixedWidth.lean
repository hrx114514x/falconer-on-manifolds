import Falconer.RenRegularWidthSubpowerHelpers
import Falconer.RenRegularCostAbsorb

namespace Falconer
noncomputable section

/-- Two additional inputs encode arbitrary nonnegative geometric
widths B=x₉-1 and C=x₁₀-1, so constants are allowed to vary at
subpower rates instead of fixing them before the exponent. -/
def renRegularCostsWithWidths (d n k:ℕ) (q t κ β:ℝ) (x:Fin 11→ℝ) : RenRegularProductCosts :=
  renRegularProductCosts d n k (x 9-1) (x 10-1) q t κ β
    (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)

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

set_option maxHeartbeats 1400000 in
/-- Uniform polynomial/subpower control of the exact normalized
regular product costs. No exponents are dropped from any of the
actual weak, saturation, or projection energy constants. -/
theorem renRegularCost_five_width_subpower
    (d k : ℕ) (q t κ β : ℝ) :
    renUniformSubpower (fun n x=>(renRegularCostsWithWidths d n k q t κ β x).Ky) ∧
    renUniformSubpower (fun n x=>(renRegularCostsWithWidths d n k q t κ β x).Kx) ∧
    renUniformSubpower (fun n x=>(renRegularCostsWithWidths d n k q t κ β x).ax) ∧
    renUniformSubpower (fun n x=>(renRegularCostsWithWidths d n k q t κ β x).aD) ∧
    renUniformSubpower (fun n x=>(renRegularCostsWithWidths d n k q t κ β x).bT) := by
  let Kp := fun (_:ℕ) (x:Fin 11→ℝ)=>x 0
  let Kr := fun (_:ℕ) (x:Fin 11→ℝ)=>x 1
  let Kt := fun (_:ℕ) (x:Fin 11→ℝ)=>x 2
  let KtM := fun (_:ℕ) (x:Fin 11→ℝ)=>x 3
  let U := fun (_:ℕ) (x:Fin 11→ℝ)=>x 4
  let Jp := fun (_:ℕ) (x:Fin 11→ℝ)=>x 5
  let J₀ := fun (_:ℕ) (x:Fin 11→ℝ)=>x 6
  let J₁ := fun (_:ℕ) (x:Fin 11→ℝ)=>x 7
  let Jf := fun (_:ℕ) (x:Fin 11→ℝ)=>x 8
  have hKp : renUniformSubpower Kp := ren_subpower_input 0
  have hKr : renUniformSubpower Kr := ren_subpower_input 1
  have hKt : renUniformSubpower Kt := ren_subpower_input 2
  have hKtM : renUniformSubpower KtM := ren_subpower_input 3
  have hU : renUniformSubpower U := ren_subpower_input 4
  have hJp : renUniformSubpower Jp := ren_subpower_input 5
  have hJ₀ : renUniformSubpower J₀ := ren_subpower_input 6
  have hJ₁ : renUniformSubpower J₁ := ren_subpower_input 7
  have hJf : renUniformSubpower Jf := ren_subpower_input 8
  let B := fun (_:ℕ) (x:Fin 11→ℝ)=>x 9-1
  let C := fun (_:ℕ) (x:Fin 11→ℝ)=>x 10-1
  have hBC : ∀ n x,(∀ i,1≤x i)→0≤B n x ∧ 0≤C n x := by
    intro n x hx; dsimp [B,C]; exact ⟨sub_nonneg.mpr (hx 9),sub_nonneg.mpr (hx 10)⟩
  have hB : renUniformSubpower (fun n x=>B n x+1) := by
    simpa [B] using (ren_subpower_input (ι:=Fin 11) 9)
  have hC : renUniformSubpower (fun n x=>C n x+1) := by
    simpa [C] using (ren_subpower_input (ι:=Fin 11) 10)
  let Bc := fun n x=>B n x+d*renDepthRadius n
  let Cc := fun n x=>C n x+B n x+5
  let Cz := fun n x=>C n x+2
  let Bz := fun (_:ℕ) (_:Fin 11→ℝ)=>(d:ℝ)
  let A₀ := fun n x=>1+2*(d:ℝ)*(C n x+1)+4*d+4*((d:ℝ)*(3*B n x+C n x))*d
  let A₁ := fun n x=>1+(d:ℝ)*(5+C n x)+(2*(d:ℝ)*(B n x+1)+(d:ℝ)*(3*B n x+C n x)+1)*(1+2*d)+d+2*d*(C n x+1)
  have hBCc : ∀ n x,(∀ i,1≤x i)→0≤Bc n x ∧ 0≤Cc n x := by
    intro n x hx; obtain ⟨hBn,hCn⟩ := hBC n x hx
    constructor
    · exact add_nonneg hBn (mul_nonneg (Nat.cast_nonneg _) (renDepthRadius_pos n).le)
    · exact add_nonneg (add_nonneg hCn hBn) (by norm_num)
  have hBCz : ∀ n x,(∀ i,1≤x i)→0≤Bz n x ∧ 0≤Cz n x := by
    intro n x hx; obtain ⟨hBn,hCn⟩ := hBC n x hx
    constructor <;> dsimp [Bz,Cz] <;> positivity
  have hBc : renUniformSubpower (fun n x=>Bc n x+1) := by
    apply ren_subpower_sandwich_inputs hB (h:=fun n x=>(B n x+1)+((d:ℝ)+1))
    · ren_budget
    · intro n x hx
      have hh : renDepthRadius n≤1 := by simpa using renDepthRadius_rpow_le_one n 1 (by norm_num)
      have hδ := (renDepthRadius_pos n).le
      dsimp [Bc]
      constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hδ,
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d)]
  have hCc : renUniformSubpower Cc := by
    convert ren_subpower_add (ren_subpower_add hC hB) (ren_subpower_const 3 (by norm_num)) using 1
    funext n x; dsimp [Cc]; ring
  have hCc' : renUniformSubpower (fun n x=>Cc n x+1) := ren_subpower_add hCc (ren_subpower_const 1 (by norm_num))
  have hCz : renUniformSubpower (fun n x=>Cz n x+1) := by
    convert ren_subpower_add hC (ren_subpower_const 2 (by norm_num)) using 1
    funext n x; dsimp [Cz]; ring
  have hBz : renUniformSubpower (fun n x=>Bz n x+1) := ren_subpower_const ((d:ℝ)+1) (by positivity)
  have hA₀ : renUniformSubpower A₀ := ren_subpower_A0_width d B C hBC hB hC
  have hA₁ : renUniformSubpower A₁ := ren_subpower_A1_width d B C hBC hB hC
  let Kpf := fun n x=>Jp n x*Kp n x
  let Kpc := fun n x=>2*Jp n x*(J₀ n x)^2*Kp n x*3^t
  let Kpz := fun n x=>32*Jp n x*(J₀ n x)^5*J₁ n x*Kp n x*Kr n x
  let Ktc := fun n x=>8*J₀ n x*J₁ n x*Kt n x*(A₀ n x)^q
  let KtcM := fun n x=>8*J₀ n x*J₁ n x*KtM n x*(A₀ n x)^κ
  let Ktz := fun n x=>64*(J₀ n x)^3*J₁ n x*Kt n x*(A₁ n x)^q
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
  let Wf := fun n x=>renGraphDualWeakCost d (2*n) (B n x) (C n x) (Kpf n x) (Kt n x) q t θ
  let Wc := fun n x=>renGraphDualWeakCost d n (Bc n x) (Cc n x) (Kpc n x) (Ktc n x) q t θ
  let Wz := fun n x=>renGraphDualWeakCost d n (Bz n x) (Cz n x) (Kpz n x) (Ktz n x) q t θ
  have hWf : renUniformSubpower Wf := ren_subpower_graph_weak_width d 2 B C q t θ hBC hB hC hKpf hKt
  have hWc : renUniformSubpower Wc := by
    simpa only [one_mul] using ren_subpower_graph_weak_width d 1 Bc Cc q t θ hBCc hBc hCc' hKpc hKtc
  have hWz : renUniformSubpower Wz := by
    simpa only [one_mul] using ren_subpower_graph_weak_width d 1 Bz Cz q t θ hBCz hBz hCz hKpz hKtz
  let af := fun n x=>renGraphDegreeFloorCost d (C n x) (Kt n x) q
  let ac := fun n x=>renGraphDegreeFloorCost d (Cc n x) (Ktc n x) q
  let az := fun n x=>renGraphDegreeFloorCost d (Cz n x) (Ktz n x) q
  have haf : renUniformSubpower af := ren_subpower_graph_degree_width d C q (fun n x h=>(hBC n x h).2) hC hKt
  have hac : renUniformSubpower ac := ren_subpower_graph_degree_width d Cc q (fun n x h=>(hBCc n x h).2) hCc' hKtc
  have haz : renUniformSubpower az := ren_subpower_graph_degree_width d Cz q (fun n x h=>(hBCz n x h).2) hCz hKtz
  let bd := fun n x=>(Wf n x*U n x)^(1/γ)
  let bc := fun n x=>(Wc n x*Wz n x*L n x*U n x*(az n x)^(-γ))^(1/γ)
  let aT := fun n x=>(ac n x)^(1+γ)/Wc n x
  let bT := fun n x=>Wz n x*L n x*U n x*(az n x)^(-γ)*bc n x
  have hbd : renUniformSubpower bd := by dsimp only [bd]; ren_budget
  have hbc : renUniformSubpower bc := by dsimp only [bc]; ren_budget
  have haT : renUniformSubpower aT := by dsimp only [aT]; ren_budget
  have hbT : renUniformSubpower bT := by dsimp only [bT]; ren_budget
  let M₀ := fun n x=>Ktc n x*(renGraphPairPlateCost d (Bc n x) (Cc n x))^q*((1+(n+1:ℕ)*2^t)*(Kpc n x*4^t))
  let L₀ := fun n x=>(((2*⌈2*Cc n x⌉₊+1)^(d-1):ℕ):ℝ)
  let R := max 1 (2*(d:ℝ))
  let A := fun n x=>renGraphAxisBandCost d (Bc n x) (Cc n x)
  let Kl := fun n x=>2*Jp n x*Kp n x*Kr n x
  have hKl : renUniformSubpower Kl := by dsimp only [Kl]; ren_budget
  have hL₀ : renUniformSubpower L₀ := by
    simp only [L₀,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ren_budget
  have hR : 0<R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA : renUniformSubpower A := ren_subpower_axis_band_width d Bc Cc hBCc hBc hCc'
  have hPair : renUniformSubpower (fun n x=>renGraphPairPlateCost d (Bc n x) (Cc n x)) :=
    ren_subpower_pair_plate_width d Bc Cc hBCc hBc hCc'
  have hN : renUniformSubpower (fun n (_:Fin 11→ℝ)=>((n+1:ℕ):ℝ)) := by
    simpa only [one_mul] using (ren_subpower_depth_add (ι:=Fin 11) 1 1 (by norm_num))
  have hM₀ : renUniformSubpower M₀ := by dsimp only [M₀]; ren_budget
  let Cq := fun n x=>(1+(n+1:ℕ)*2^q)^2*(Kl n x*4^t)*(Ktc n x*(A n x)^q)
  let Cp := fun n x=>(2*R+1)^k*2^t*(Kl n x*4^t)
  let Cβ := fun n x=>(1+(n+1:ℕ)*2^β)^(k+2)*(Cp n x)^(k+1)*(KtcM n x*(A n x)^κ)
  let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
  let Lf := fun n x=>renOriginalFineParentDegreeCost d (B n x) (C n x) (Kt n x) q
  let a₀ := fun n x=>1/(2*H₀ n x*Lf n x*bc n x)
  let κ' := (β/2)/((k+2:ℕ):ℝ)
  let Kq := fun n x=>(16*Cq n x/(a₀ n x)^2)*2^q
  let Kκ := fun n x=>max 1 (((4*Cβ n x*(2/a₀ n x)^(k+2))*H^β)^(1/((k+2:ℕ):ℝ)))
  have hCq : renUniformSubpower Cq := by dsimp only [Cq]; ren_budget
  have hCp : renUniformSubpower Cp := by dsimp only [Cp]; ren_budget
  have hCβ : renUniformSubpower Cβ := by dsimp only [Cβ]; ren_budget
  have hH : 0<H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLf : renUniformSubpower Lf := ren_subpower_parent_degree_width d B C q hBC hB hC hKt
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
  · change renUniformSubpower (fun n x=>32768*(M₀ n x)^2*((bT n x)/(ac n x))^2*(L₀ n x)*(4*Cc n x+4)^(t-q))
    exact ren_subpower_mul (ren_subpower_mul (ren_subpower_mul (ren_subpower_mul
      (ren_subpower_const 32768 (by norm_num)) (ren_subpower_pow hM₀ 2)) (ren_subpower_pow (ren_subpower_div hbT hac) 2))
      hL₀) (by ren_budget)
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

/-- All geometry widths may be selected after the small exponent;
only the depth threshold depends on the fixed widths. -/
theorem renRegularCost_five_absorb_fixed_width
    (d k:ℕ) (q t κ β η:ℝ) (hη:0<η) :
    ∃ ε:ℝ, ε>0 ∧ ∀ B C:ℝ,0≤B→0≤C→∃ N:ℕ,∀ n≥N,∀ x:Fin 9→ℝ,
      (∀ i,1≤x i ∧ x i≤renDepthRadius n^(-ε)) →
      let c := renRegularCostsFromLosses d n k B C q t κ β x
      let δ := renDepthRadius n
      c.Ky≤δ^(-η) ∧ c.Kx≤δ^(-η) ∧ δ^η≤c.ax ∧ δ^η≤c.aD ∧ c.bT≤δ^(-η) := by
  classical
  let c := fun n x=>renRegularCostsWithWidths d n k q t κ β x
  let f := fun (i:Fin 5) n x=>(![ (c n x).Ky,(c n x).Kx,(c n x).ax,(c n x).aD,(c n x).bT] : Fin 5→ℝ) i
  obtain ⟨hy,hx,ha,hD,hT⟩ := renRegularCost_five_width_subpower d k q t κ β
  have hF : ∀ i∈(Finset.univ:Finset (Fin 5)),renUniformSubpower (f i) := by
    intro i hi
    fin_cases i <;> simp [f,c] <;> assumption
  obtain ⟨ε,hε,N₀,hN₀⟩ := ren_subpower_finite_family Finset.univ f hF η hη
  refine ⟨ε,hε,?_⟩
  intro B C hB hC
  obtain ⟨N₁,hN₁⟩ := renDepthRadius_eventually_neg_ge ε (max (B+1) (C+1)) hε
  refine ⟨max N₀ N₁,?_⟩
  intro n hn x hx
  let y : Fin 11→ℝ := fun i=>if h:i.val<9 then x ⟨i.val,h⟩ else if i.val=9 then B+1 else C+1
  have hy : ∀ i,1≤y i ∧ y i≤renDepthRadius n^(-ε) := by
    intro i
    by_cases h:i.val<9
    · simpa [y,h] using hx ⟨i.val,h⟩
    · by_cases he:i.val=9
      · simp [y,h,he,hB]
        exact (le_max_left _ _).trans (hN₁ n (by omega))
      · simp [y,h,he,hC]
        exact (le_max_right _ _).trans (hN₁ n (by omega))
  have heq : c n y=renRegularCostsFromLosses d n k B C q t κ β x := by
    have hy9 : y 9=B+1 := rfl
    have hy10 : y 10=C+1 := rfl
    have hys (i:Fin 9) : y ⟨i.val,by omega⟩=x i := by
      unfold y
      rw [dif_pos i.isLt]
    dsimp [c,renRegularCostsWithWidths,renRegularCostsFromLosses]
    rw [hy9,hy10,add_sub_cancel_right,add_sub_cancel_right]
    congr 1 <;> first | rfl | exact hys _
  dsimp only
  have h := hN₀ n (by omega) y hy
  rw [←heq]
  exact ⟨(h 0 (Finset.mem_univ _)).2,(h 1 (Finset.mem_univ _)).2,
    (h 2 (Finset.mem_univ _)).1,(h 3 (Finset.mem_univ _)).1,(h 4 (Finset.mem_univ _)).2⟩

end
end Falconer
