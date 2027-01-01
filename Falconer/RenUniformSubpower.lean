import Falconer.RenDyadicNets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Falconer
noncomputable section
open Filter
open scoped Topology

/-- dyadic radius powers are ordinary exponentially vanishing sequences. -/
theorem renDepthRadius_rpow_exp (n : ℕ) (η : ℝ) :
    renDepthRadius n^η=Real.exp (-(η*Real.log 2)*(n:ℝ)) := by
  rw [Real.rpow_def_of_pos (renDepthRadius_pos n)]
  unfold renDepthRadius
  rw [Real.log_pow,Real.log_inv]
  congr 1
  ring

theorem renDepthRadius_rpow_tendsto_zero (η : ℝ) (hη : 0<η) :
    Tendsto (fun n:ℕ=>renDepthRadius n^η) atTop (𝓝 0) := by
  have ha : 0≤( (2:ℝ)⁻¹)^η := Real.rpow_nonneg (by norm_num) _
  have ha' : ((2:ℝ)⁻¹)^η<1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one ha ha'
  refine h.congr (fun n=>?_ )
  unfold renDepthRadius
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(2:ℝ)⁻¹),mul_comm,
    Real.rpow_mul (by norm_num : 0≤(2:ℝ)⁻¹),Real.rpow_natCast]

theorem renDepthRadius_rpow_le_one (n : ℕ) (η : ℝ) (hη : 0≤η) :
    renDepthRadius n^η≤1 := Real.rpow_le_one (renDepthRadius_pos n).le
    (by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)) hη

/-- Subpower control uniformly over varying original loss factors. The
allowed exponent ε is selected once for a target η, uniformly in all
input parameters and all sufficiently large dyadic depths. -/
def renUniformSubpower {ι : Type*} (f : ℕ→(ι→ℝ)→ℝ) : Prop :=
  ∀ η : ℝ, η>0 → ∃ ε : ℝ, ε>0 ∧ ∃ N : ℕ,∀ n≥N,∀ x:ι→ℝ,
      (∀ i,1≤x i ∧ x i≤renDepthRadius n^(-ε)) →
      renDepthRadius n^η≤f n x ∧ f n x≤renDepthRadius n^(-η)

theorem ren_subpower_input {ι : Type*} (i : ι) :
    renUniformSubpower (fun _ (x:ι→ℝ)=>x i) := by
  intro η hη
  refine ⟨η,hη,0,fun n _ x hx=>⟨(renDepthRadius_rpow_le_one n η hη.le).trans (hx i).1,(hx i).2⟩⟩

theorem ren_subpower_uniform_bounds {ι : Type*} (f : ℕ→(ι→ℝ)→ℝ)
    (a b : ℝ) (ha : 0<a)
    (h : ∀ n x,a≤f n x ∧ f n x≤b) :
    renUniformSubpower f := by
  intro η hη
  have hmin : 0<min a (1/(max 1 b)) := by positivity
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero η hη).eventually (gt_mem_nhds hmin))
  refine ⟨η,hη,N,?_⟩
  intro n hn x _
  have hsmall : renDepthRadius n^η<min a (1/max 1 b) := hN n hn
  refine ⟨(hsmall.le.trans (min_le_left _ _)).trans (h n x).1,?_⟩
  rw [Real.rpow_neg (renDepthRadius_pos n).le]
  exact (h n x).2.trans ((le_max_right 1 b).trans (by
    have hh := hsmall.le.trans (min_le_right _ _)
    have hb : 0<max 1 b := by positivity
    have hp := Real.rpow_pos_of_pos (renDepthRadius_pos n) η
    exact (le_inv_comm₀ hb hp).mpr (by simpa [one_div] using hh)))

theorem ren_subpower_const {ι : Type*} (a : ℝ) (ha : 0<a) :
    renUniformSubpower (fun (_:ℕ) (_:ι→ℝ)=>a) :=
  ren_subpower_uniform_bounds _ a a ha (fun _ _=>⟨le_rfl,le_rfl⟩)

theorem ren_subpower_depth_add {ι : Type*} (m j : ℕ) (hj : 0<j) :
    renUniformSubpower (fun n (_:ι→ℝ)=>(m*n+j:ℕ)) := by
  intro η hη
  let c := η*Real.log 2
  have hc : 0<c := mul_pos hη (Real.log_pos one_lt_two)
  have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hT' : Tendsto (fun n:ℕ=>(n:ℝ)*renDepthRadius n^η) atTop (𝓝 0) := by
    apply hT.congr
    intro n
    rw [renDepthRadius_rpow_exp]
    simp [c]
  have hA := (hT'.const_mul (m:ℝ)).add ((renDepthRadius_rpow_tendsto_zero η hη).const_mul (j:ℝ))
  have hB : Tendsto (fun n:ℕ=>((m*n+j:ℕ):ℝ)*renDepthRadius n^η) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc] using hA
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hB.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨η,hη,N,?_⟩
  intro n hn x _
  have h : 1≤((m*n+j:ℕ):ℝ) := by exact_mod_cast (show 1≤m*n+j by omega)
  refine ⟨(renDepthRadius_rpow_le_one n η hη.le).trans h,?_⟩
  rw [Real.rpow_neg (renDepthRadius_pos n).le]
  rw [←one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (renDepthRadius_pos n) η)).mpr (hN n hn).le

theorem ren_subpower_pair {ι : Type*} {f g : ℕ→(ι→ℝ)→ℝ}
    (hf : renUniformSubpower f) (hg : renUniformSubpower g) (η : ℝ) (hη : 0<η) :
    ∃ ε : ℝ, ε>0 ∧ ∃ N : ℕ,∀ n≥N,∀ x:ι→ℝ,
      (∀ i,1≤x i ∧ x i≤renDepthRadius n^(-ε)) →
      (renDepthRadius n^η≤f n x ∧ f n x≤renDepthRadius n^(-η)) ∧
      (renDepthRadius n^η≤g n x ∧ g n x≤renDepthRadius n^(-η)) := by
  obtain ⟨ε,hε,N,hN⟩ := hf η hη
  obtain ⟨ε',hε',N',hN'⟩ := hg η hη
  refine ⟨min ε ε',lt_min hε hε',max N N',?_⟩
  intro n hn x hx
  have hδ := renDepthRadius_pos n
  have hδ1 : renDepthRadius n≤1 := by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨hN n ((le_max_left _ _).trans hn) x (fun i=>⟨(hx i).1,?_⟩),
    hN' n ((le_max_right _ _).trans hn) x (fun i=>⟨(hx i).1,?_⟩)⟩
  · exact (hx i).2.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_left _ _)))
  · exact (hx i).2.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_right _ _)))

theorem ren_subpower_mul {ι : Type*} {f g : ℕ→(ι→ℝ)→ℝ}
    (hf : renUniformSubpower f) (hg : renUniformSubpower g) :
    renUniformSubpower (fun n x=>f n x*g n x) := by
  intro η hη
  obtain ⟨ε,hε,N,hN⟩ := ren_subpower_pair hf hg (η/2) (by positivity)
  refine ⟨ε,hε,N,?_⟩
  intro n hn x hx
  obtain ⟨hf,hg⟩ := hN n hn x hx
  have hδ := renDepthRadius_pos n
  constructor
  · rw [show η=η/2+η/2 by ring,Real.rpow_add hδ]
    exact mul_le_mul hf.1 hg.1 (Real.rpow_nonneg hδ.le _) ((Real.rpow_nonneg hδ.le _).trans hf.1)
  · rw [show -η= -(η/2)+ -(η/2) by ring,Real.rpow_add hδ]
    exact mul_le_mul hf.2 hg.2 ((Real.rpow_nonneg hδ.le _).trans hg.1) (Real.rpow_nonneg hδ.le _)

theorem ren_subpower_inv {ι : Type*} {f : ℕ→(ι→ℝ)→ℝ} (hf : renUniformSubpower f) :
    renUniformSubpower (fun n x=>(f n x)⁻¹) := by
  intro η hη
  obtain ⟨ε,hε,N,hN⟩ := hf η hη
  refine ⟨ε,hε,N,?_⟩
  intro n hn x hx
  obtain ⟨hl,hu⟩ := hN n hn x hx
  have hp : 0<renDepthRadius n^η := Real.rpow_pos_of_pos (renDepthRadius_pos n) _
  rw [Real.rpow_neg (renDepthRadius_pos n).le] at hu ⊢
  exact ⟨(le_inv_comm₀ hp (hp.trans_le hl)).mpr hu,inv_le_inv₀ (hp.trans_le hl) hp |>.mpr hl⟩

theorem ren_subpower_div {ι : Type*} {f g : ℕ→(ι→ℝ)→ℝ}
    (hf : renUniformSubpower f) (hg : renUniformSubpower g) :
    renUniformSubpower (fun n x=>f n x/g n x) := by
  simpa only [div_eq_mul_inv] using ren_subpower_mul hf (ren_subpower_inv hg)

theorem ren_subpower_add {ι : Type*} {f g : ℕ→(ι→ℝ)→ℝ}
    (hf : renUniformSubpower f) (hg : renUniformSubpower g) :
    renUniformSubpower (fun n x=>f n x+g n x) := by
  intro η hη
  obtain ⟨ε,hε,N,hN⟩ := ren_subpower_pair hf hg (η/2) (by positivity)
  obtain ⟨N',hN'⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero (η/2) (by positivity)).eventually
      (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)))
  refine ⟨ε,hε,max N N',?_⟩
  intro n hn x hx
  obtain ⟨hf,hg⟩ := hN n ((le_max_left _ _).trans hn) x hx
  have hsmall : renDepthRadius n^(η/2)<1/2 := hN' n ((le_max_right _ _).trans hn)
  let δ := renDepthRadius n
  have hδ : 0<δ := renDepthRadius_pos n
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show η/2≤η by linarith)).trans
      (hf.1.trans (le_add_of_nonneg_right ((Real.rpow_nonneg hδ.le (η/2)).trans hg.1)))
  · have hpow : 2*δ^(-(η/2))≤δ^(-η) := by
      have hpos : 0<δ^(-(η/2)) := Real.rpow_pos_of_pos hδ _
      have h2 : 2≤δ^(-(η/2)) := by
        rw [Real.rpow_neg hδ.le]
        rw [←one_div]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ (η/2))).mpr (by linarith)
      calc
        _ ≤ δ^(-(η/2))*δ^(-(η/2)) := mul_le_mul_of_nonneg_right h2 hpos.le
        _ = _ := by rw [←Real.rpow_add hδ]; congr 1 <;> ring
    exact (add_le_add hf.2 hg.2).trans (by linarith)

theorem ren_subpower_max {ι : Type*} {f g : ℕ→(ι→ℝ)→ℝ}
    (hf : renUniformSubpower f) (hg : renUniformSubpower g) :
    renUniformSubpower (fun n x=>max (f n x) (g n x)) := by
  intro η hη
  obtain ⟨ε,hε,N,hN⟩ := ren_subpower_pair hf hg η hη
  refine ⟨ε,hε,N,?_⟩
  intro n hn x hx
  obtain ⟨hf,hg⟩ := hN n hn x hx
  exact ⟨hf.1.trans (le_max_left _ _),max_le hf.2 hg.2⟩

theorem ren_subpower_rpow {ι : Type*} {f : ℕ→(ι→ℝ)→ℝ} (hf : renUniformSubpower f) (s : ℝ) :
    renUniformSubpower (fun n x=>(f n x)^s) := by
  intro η hη
  let ν := η/(|s|+1)
  have hν : 0<ν := by positivity
  obtain ⟨ε,hε,N,hN⟩ := hf ν hν
  refine ⟨ε,hε,N,?_⟩
  intro n hn x hx
  obtain ⟨hf,hu⟩ := hN n hn x hx
  let δ := renDepthRadius n
  have hδ : 0<δ := renDepthRadius_pos n
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hνs : ν*|s|≤η := by
    dsimp [ν]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < |s|+1)).mpr
    nlinarith [abs_nonneg s]
  have hpos : 0<f n x := (Real.rpow_pos_of_pos hδ _).trans_le hf
  by_cases hs : 0≤s
  · have hh : ν*s≤η := by simpa [abs_of_nonneg hs] using hνs
    constructor
    · exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hh).trans (by
        rw [Real.rpow_mul hδ.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hδ.le _) hf hs)
    · exact (Real.rpow_le_rpow hpos.le hu hs).trans (by
        rw [←Real.rpow_mul hδ.le]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  · have hh : -(ν*s)≤η := by simpa [abs_of_neg (lt_of_not_ge hs),mul_neg] using hνs
    constructor
    · exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -ν*s≤η)).trans (by
        rw [Real.rpow_mul hδ.le]
        exact Real.rpow_le_rpow_of_nonpos hpos hu (le_of_not_ge hs))
    · exact (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδ _) hf (le_of_not_ge hs)).trans
        (by rw [←Real.rpow_mul hδ.le]; exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))

theorem ren_subpower_pow {ι : Type*} {f : ℕ→(ι→ℝ)→ℝ} (hf : renUniformSubpower f) (s : ℕ) :
    renUniformSubpower (fun n x=>(f n x)^s) := by
  simpa only [Real.rpow_natCast] using ren_subpower_rpow hf (s:ℝ)

end
end Falconer
