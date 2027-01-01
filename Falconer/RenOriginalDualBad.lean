import Falconer.RenUniformOriginalDraw
import Falconer.RenActualGraphDraw
import Falconer.RenGraphDualNice
import Falconer.RenActualGeometryBridge

/-! Actual original angular bad-law estimate conditional only on the
dual-incidence lower bound at that resolution. The fixed-moment
sampling, canonical graph construction, occupied-cell tests, and
nice-configuration selection are all proved above. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ}
local notation "H" => RenGraphSampleSpace d

set_option maxHeartbeats 2000000 in
/-- The quantitative normalized original law-to-graph bridge. The
original angular measure itself is tested on the bad set, not its
restriction normalized after conditioning. One uniform N₀ suffices
for all admissible original laws and their finite grid tube lists. -/
theorem ren_original_bad_small_of_dual
    (hd : 0<d) (b : OrthonormalBasis (Fin d) ℝ H)
    (μE : Measure H) [μE.IsAddHaarMeasure]
    (μP : Measure (H →L[ℝ] H)) [μP.IsAddHaarMeasure]
    (R₀ q t κ u ε C Cwidth Cm : ℝ) (M : ℕ)
    (hR₀ : 0≤R₀) (hR₀1 : R₀<1)
    (hq : 0≤q) (ht : 0≤t) (hκ : 0≤κ) (hκq : κ≤q)
    (hu : 0<u) (hε : 10*u<ε) (hC : 1≤C)
    (hWidth : 0≤Cwidth) (hCm : 0≤Cm) :
    ∃ N₀ : ℕ, ∀ N≥N₀,
      let R := (renDepthRadius N)⁻¹
      let δ := renDepthRadius N
      renGraphDualNiceLowerAt b N M q t κ ε 1 (2*Cwidth+5) →
      ∀ (α σ : Measure H) [IsFiniteMeasure α] [IsFiniteMeasure σ],
        α univ≤1 → σ univ≤1 →
        ∀ (G : Finset H) (m : ℕ), (m:ℝ)≤Cm*R^(q+u) →
        σ (sphere (0:H) 1)ᶜ=0 → α (closedBall (0:H) R₀)ᶜ=0 →
        (∀ tag ∈ ({1,2}:Finset (Fin 3)), ∀ r : ℝ,
          δ≤r → r≤1 → ∀ B : Set H, renRawTest R₀ M tag r B →
          σ B≤ENNReal.ofReal (C*R^u*r^(if tag=1 then q else κ))) →
        (∀ r : ℝ, δ≤r → r≤1 → ∀ B : Set H, renRawTest R₀ M 0 r B →
          α B≤ENNReal.ofReal (C*R^u*r^t)) →
        σ (renBadDirections α G m (Cwidth*δ) (ENNReal.ofReal (δ^u))) <
          ENNReal.ofReal (δ^u) := by
  classical
  let C₀ : ℝ := 2*(2^q+2^κ+2^t)
  let Kp : ℝ := ((d:ℝ)+1)^(2*t)*(2*C₀^2*(d:ℝ)^t*(2+2*(d:ℝ))^t)
  let K1 : ℝ := (2*2^q)*renGraphCapConstant d C₀ q
  let KM : ℝ := renGraphPlaneConstant d C₀ q κ
  let K : ℝ := max (max 1 (2*Cm)) (max Kp (max K1 KM))
  have hK : 1≤K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKT : 2*Cm≤K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKp : Kp≤K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK1 : K1≤K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hKM : KM≤K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC₀ : 0<C₀ := by dsimp [C₀]; positivity
  have hnq : 0≤(2:ℝ)^q := by positivity
  have hnκ : 0≤(2:ℝ)^κ := by positivity
  have hnt : 0≤(2:ℝ)^t := by positivity
  have hCq : 2*2^q≤C₀ := by dsimp [C₀]; linarith
  have hCκ : 2*2^κ≤C₀ := by dsimp [C₀]; linarith
  have hCt : 2*2^t≤C₀ := by dsimp [C₀]; linarith
  obtain ⟨N₁,hdraw⟩ := ren_uniform_original_draw μE μP R₀ q t κ u C hR₀ hq ht hκ hκq hu hC
  obtain ⟨N₂,hcontr⟩ := renGraph_eventual_dual_contradiction b M q t κ u ε K 1
    (2*Cwidth+5) hq ht hκ hu hε hK
  have hev := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop
    ((d:ℝ)/(1-R₀))
  obtain ⟨N₃,hN₃⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN R δ hdeep α σ instα instσ hα hσ G m hm hσunit hαball hσtest hαtest
  have hδ : 0<δ := renDepthRadius_pos N
  have hRpow : R=(2:ℝ)^N := renDepthRadius_inv_pow N
  have hR : 0<R := inv_pos.mpr hδ
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hR1 : 1≤R := (one_le_inv₀ hδ).mpr hδ1
  have he (a : ℝ) : R^(-a)=δ^a := by
    dsimp only [R]
    rw [Real.inv_rpow hδ.le,Real.rpow_neg hδ.le,inv_inv]
  have he' (a : ℝ) : δ^(-a)=R^a := by rw [← he (-a),neg_neg]
  have hcenter : R₀+(d:ℝ)*δ≤1 := by
    have hbig : (d:ℝ)/(1-R₀)≤R := by
      rw [hRpow]
      exact hN₃ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hh := (div_le_iff₀ (sub_pos.mpr hR₀1)).mp hbig
    have hh' := mul_le_mul_of_nonneg_right hh hδ.le
    rw [show R*(1-R₀)*δ=1-R₀ by change δ⁻¹*(1-R₀)*δ=1-R₀; field_simp [hδ.ne']] at hh'
    linarith
  apply lt_of_not_ge
  intro hbad
  have hbad' : ENNReal.ofReal (R^(-u)) ≤
      σ (renBadDirections α G m (Cwidth*δ) (ENNReal.ofReal (R^(-u)))) := by
    rw [he]
    exact hbad
  obtain ⟨l,x,hl,hgoodL,hMass,hx,hgoodX⟩ := hdraw N ((le_max_left _ _).trans hN) α σ
    hα hσ G m M (Cwidth*δ) hσunit hαball hbad' hσtest hαtest
  let n := ⌈R^q⌉₊
  let p := ⌈R^t⌉₊
  have hn : 0<n := by exact_mod_cast (show (0:ℝ)<n from
    (Real.rpow_pos_of_pos hR _).trans_le (Nat.le_ceil _))
  have hp : 0<p := by exact_mod_cast (show (0:ℝ)<p from
    (Real.rpow_pos_of_pos hR _).trans_le (Nat.le_ceil _))
  have hn' : (n:ℝ)≤2*δ^(-q) := by
    exact renDepthRadius_sample_ceiling N (u:=u) hq |>.1
  have hp' : (p:ℝ)≤2*δ^(-t) := by
    exact renDepthRadius_sample_ceiling N (u:=u) ht |>.1
  have hl' (i : Fin n) : l i ∈ renBadDirections α G m (Cwidth*δ) (ENNReal.ofReal (δ^u))
      ∩ sphere (0:H) 1 := by
    rw [← he]
    exact hl i
  have hx' (i : Fin p) : x i ∈ renRichRegion
      (renBadSelectedRelation α G m (Cwidth*δ) (ENNReal.ofReal (δ^u))) l (δ^u)
      ∩ closedBall (0:H) R₀ := by
    rw [← he]
    exact hx i
  have hcb (tag : Fin 3) (_ : tag∈({1,2}:Finset (Fin 3))) :
      2*2^(if tag=1 then q else κ)≤C₀ := by
    by_cases h : tag=1 <;> simp [h,hCq,hCκ]
  have hbb (tag : Fin 3) (_ : tag∈({1,2}:Finset (Fin 3))) :
      0≤(if tag=1 then q else κ) := by by_cases h : tag=1 <;> simp [h,hq,hκ]
  have hball : ∀ v∈closedBall (0:H) R₀, ∀ r≥δ,
      (renSampleOccupancy (closedBall v r) x:ℝ)≤C₀*δ^(-4*u)*(p:ℝ)*r^t := by
    intro v hv r hr
    exact renNetGood_all_radii R₀ M N ({0}:Finset (Fin 3)) (fun _ => t) hu.le x hgoodX
      (fun _ _ => hCt) (fun _ _ => ht) 0 (by simp) r hr (closedBall v r)
      (by simp only [renRawTest,if_pos rfl]; exact ⟨v,hv,rfl⟩)
  have hcap : ∀ v∈sphere (0:H) 1, ∀ r≥δ,
      (renSampleOccupancy (sphere (0:H) 1∩closedBall v r) l:ℝ)≤C₀*δ^(-4*u)*(n:ℝ)*r^q := by
    intro v hv r hr
    have hh := renNetGood_all_radii R₀ M N ({1,2}:Finset (Fin 3))
      (fun tag => if tag=1 then q else κ) hu.le l hgoodL hcb hbb 1 (by simp) r hr
      (sphere (0:H) 1∩closedBall v r)
      (by simp only [renRawTest,if_neg (show (1:Fin 3)≠0 by decide),if_pos rfl]; exact ⟨v,hv,rfl⟩)
    simpa using hh
  have hplane : ∀ W : Submodule ℝ H, Module.finrank ℝ W=M → ∀ r≥δ,
      (renSampleOccupancy (sphere (0:H) 1∩{y | ‖y-renProjection W y‖≤r}) l:ℝ)
        ≤C₀*δ^(-4*u)*(n:ℝ)*r^κ := by
    intro W hW r hr
    have hh := renNetGood_all_radii R₀ M N ({1,2}:Finset (Fin 3))
      (fun tag => if tag=1 then q else κ) hu.le l hgoodL hcb hbb 2 (by simp) r hr
      (sphere (0:H) 1∩{y | ‖y-renProjection W y‖≤r})
      (by simp only [renRawTest,if_neg (show (2:Fin 3)≠0 by decide),
        if_neg (show (2:Fin 3)≠1 by decide)]; exact ⟨renProjection W,⟨W,hW,rfl⟩,rfl⟩)
    simpa [show (2:Fin 3)≠1 by decide] using hh
  let o : Fin d → ℝ := 0
  let P := renSampleCells b o δ x
  obtain ⟨S,E,hPlower,hPball,hScard,hCanon,hEdge,hLocal⟩ :=
    ren_actual_graph_geometry_of_point_draw hn hd b o α G m M hδ hδ1 hWidth hR₀1.le hC₀
      ht hq hκ hn' hp' l x hl' hx' hball hcap hplane
  let F := fun p₀ => RenGraphNetTube.pointBush S E p₀
  have hP : P.Nonempty := renGraph_sample_cells_nonempty hp b o δ x
  have hBound : ∀ p₀∈P, ‖renSampleCellCorner b o δ p₀‖≤1 := by
    intro p₀ hp₀
    exact (renGraph_sample_center_norm_bound b o hδ x (fun i => (hx' i).2) p₀ hp₀).trans hcenter
  have hF : ∀ p₀∈P, (F p₀).Nonempty ∧ F p₀⊆S ∧
      ∀ t'∈F p₀, t'.hit δ ((2*Cwidth+5)*δ) (RenGraphNetTube.gridPoint o δ p₀) := by
    intro p₀ hp₀
    have hL := (hLocal p₀ hp₀).1
    have hPos : 0<(n:ℝ)*δ^(5*u)/renGraphRichConstant d C₀ q := by unfold renGraphRichConstant; positivity
    have hnon : (F p₀).Nonempty := Finset.card_pos.mp (by exact_mod_cast hPos.trans_le hL)
    refine ⟨hnon,Finset.filter_subset _ _,?_⟩
    intro t' ht'
    exact (hEdge (p₀,t') (Finset.mem_filter.mp ht').2).2.2
  have hTotal : (S.card:ℝ)≤K*R^(2*q+u) := by
    calc
      _ ≤ (n:ℝ)*m := by exact_mod_cast hScard
      _ ≤ (2*δ^(-q))*(Cm*R^(q+u)) := mul_le_mul hn' hm (Nat.cast_nonneg _) (by positivity)
      _ = (2*Cm)*R^(2*q+u) := by
        calc
          _ = (2*Cm)*(R^q*R^(q+u)) := by rw [he' q]; ring
          _ = _ := by rw [← Real.rpow_add hR,show q+(q+u)=2*q+u by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKT (Real.rpow_nonneg hR.le _)
  have hPcube : ∀ c r, δ≤r → (renGraphPointCubeCount b o δ P c r:ℝ)≤
      K*R^(8*u)*P.card*r^t := by
    intro c r hr
    have hcorner (z : H) (r : ℝ) (hr : δ≤r) :
        (((P.filter fun p => renSampleCellCorner b o δ p∈closedBall z r).card:ℝ))
        ≤ (2*C₀^2*(d:ℝ)^t*(2+2*(d:ℝ))^t*δ^(-8*u))*P.card*r^t := hPball z r hr
    have hh := renCellCubeHits_bound b o hδ P _ t (by positivity) ht hcorner c r hr
    change (renGraphPointCubeCount b o δ P c r:ℝ)≤_ at hh
    calc
      _ ≤ _ := hh
      _ = Kp*R^(8*u)*P.card*r^t := by dsimp only [Kp]; rw [show (-8:ℝ)*u=-(8*u) by ring, he' (8*u)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKp (Real.rpow_nonneg hR.le _)) (Nat.cast_nonneg _)) (Real.rpow_nonneg (hδ.le.trans hr) _)
  have hPlate1 : ∀ p₀∈P, ∀ c : H, ∀ W : Submodule ℝ H, Module.finrank ℝ W=1 →
      ∀ r, δ≤r → ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(2*Cwidth+5+1))*δ)
        c W r (F p₀)).card:ℝ)≤K*R^(9*u)*(F p₀).card*r^q := by
    intro p₀ hp₀ c W hW r hr
    have hh := (hLocal p₀ hp₀).2.2.2.2 W hW r hr
      ((2*(d:ℝ)*(2*Cwidth+5+1))*δ) (by positivity) c
    change ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(2*Cwidth+5+1))*δ)
      c W r (F p₀)).card:ℝ)≤_ at hh
    calc
      _ ≤ _ := hh
      _ = K1*R^(9*u)*(F p₀).card*r^q := by dsimp only [K1,F]; rw [show (-9:ℝ)*u=-(9*u) by ring, he' (9*u)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg hR.le _)) (Nat.cast_nonneg _)) (Real.rpow_nonneg (hδ.le.trans hr) _)
  have hPlateM : ∀ p₀∈P, ∀ c : H, ∀ W : Submodule ℝ H, Module.finrank ℝ W=M →
      ∀ r, δ≤r → ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(2*Cwidth+5+1))*δ)
        c W r (F p₀)).card:ℝ)≤K*R^(9*u)*(F p₀).card*r^κ := by
    intro p₀ hp₀ c W hW r hr
    have hh := (hLocal p₀ hp₀).2.2.2.1 W hW r hr
      ((2*(d:ℝ)*(2*Cwidth+5+1))*δ) (by positivity) c
    change ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(2*Cwidth+5+1))*δ)
      c W r (F p₀)).card:ℝ)≤_ at hh
    calc
      _ ≤ _ := hh
      _ = KM*R^(9*u)*(F p₀).card*r^κ := by dsimp only [KM,F]; rw [show (-9:ℝ)*u=-(9*u) by ring, he' (9*u)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg hR.le _)) (Nat.cast_nonneg _)) (Real.rpow_nonneg (hδ.le.trans hr) _)
  exact hcontr N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    o P S F hdeep hP hBound hCanon hF (by simpa [hRpow] using hTotal)
    (by simpa [hRpow] using hPcube) (by simpa [hRpow] using hPlate1)
    (by simpa [hRpow] using hPlateM)

end
end Falconer
