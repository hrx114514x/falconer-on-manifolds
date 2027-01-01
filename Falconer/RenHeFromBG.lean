import Falconer.RenHeUniformSegment

namespace Falconer
noncomputable section
open Set Finset Filter Metric
open scoped BigOperators Pointwise Topology
open Classical

/-- The explicit independent real single-scale specialization of
Bourgain-Gamburd Corollary 8 (arXiv:1108.6264), equivalently He
Theorem 6. Finite bounded real input; variable α and fixed positive
relative precision β. The following theorem does not assume the
fat interval itself. -/
def renRealBGSmallSegment (κ : ℝ) : Prop :=
  ∃ C:ℝ, 0≤C ∧ ∃ β:ℝ, 0<β ∧ ∃ j:ℕ, ∃ δ₀:ℝ,0<δ₀ ∧
    ∀ δ:ℝ,0<δ → δ≤δ₀ → ∀ A:Finset ℝ,
      (∀ a∈A,|a|≤1) →
      δ^(-κ)≤(renBSGBallNum δ (A:Set ℝ):ℝ) →
      ∃ α∈Icc (0:ℝ) C, renHeSegment (A:Set ℝ) j δ α β

theorem renHe_translate_ballNum (δ c : ℝ) (A : Finset ℝ) :
    renBSGBallNum δ ((A.image fun x=>x-c):Set ℝ)=renBSGBallNum δ (A:Set ℝ) := by
  let e : ℝ≃ℝ :=
    ⟨fun x=>x-c,fun x=>x+c,by intro x; ring,by intro x; ring⟩
  have he (x y:ℝ) : dist (e x) (e y)=dist x y := by
    dsimp [e]
    rw [Real.dist_eq,Real.dist_eq,show x-c-(y-c)=x-y by ring]
  have h := renScalarBallNum_equiv e he δ (A:Set ℝ)
  convert h using 2
  ext x
  simp [e]

/-- Genuine inclusion of generated sets when every seed is already in
a fixed stage of the other ring. -/
theorem renHe_generated_stage_sub (S T : Set ℝ) (i : ℕ)
    (h : T⊆renScalarGenerated S i) :
    ∀ j, renScalarGenerated T j⊆renScalarGenerated S (i+j) := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih =>
    intro z hz
    change z∈renScalarGenerated T j ∪ _ at hz
    change z∈renScalarGenerated S (i+j) ∪ _
    rcases hz with hz|⟨a,ha,b,hb,hz⟩
    · exact Or.inl (ih hz)
    · exact Or.inr ⟨a,ih ha,b,ih hb,hz⟩

/-- The real He fat interval follows from only the single-scale
Bourgain-Gamburd segment statement at exponent κ/2. All-radius lower
bounds transfer to the finite geometric sequence of resolutions,
uniformized segment exponents give legitimate input scales ≥δ, and
actual residuals are added in bounded ring depth. -/
theorem renRealHeFatInterval_of_BG {κ : ℝ} (hκ : 0<κ)
    (hBG : renRealBGSmallSegment (κ/2)) : renRealHeFatInterval κ := by
  obtain ⟨C,hC,β,hβ,j,dg,hdg,hsegment⟩ := hBG
  obtain ⟨M,hM,N,du,hdu,huniform⟩ := renHe_uniform_segment hC hβ
  let b := β/8
  have hb : 0<b := by dsimp [b]; positivity
  have hMp : 0<M := by linarith
  refine ⟨1/4,by norm_num,by norm_num,?_⟩
  intro θ hθ
  obtain ⟨n,hstitch⟩ := renHe_interval_stitch_powers_uniform hMp hb hθ
  let q := M/(M+b)
  have hMb : 0<M+b := by positivity
  have hq : 0<q := div_pos hMp hMb
  have hq1 : q≤1 := (div_le_one hMb).mpr (by linarith)
  let τ := q^n/(M+b)
  have hτ : 0<τ := by positivity
  let e := τ*κ/2
  have he : 0<e := by dsimp [e]; positivity
  let d0 := min dg du
  have hd0 : 0<d0 := lt_min hdg hdu
  obtain ⟨d,hd,hsmall⟩ := renLi_small_const_power hτ d0⁻¹
  refine ⟨e,he,1+(j+N+n),min d 1,lt_min hd (by norm_num),?_⟩
  intro δ hδ hδd A hA hAr hAc
  have hδd' : δ≤d := hδd.trans (min_le_left _ _)
  have hδ1 : δ≤1 := hδd.trans (min_le_right _ _)
  obtain ⟨c,hc⟩ := hA
  let P := A.image (fun a=>a-c)
  have hP : ∀ a∈P,|a|≤1 := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have ht := abs_sub (x-1) (c-1)
    rw [show x-1-(c-1)=x-c by ring] at ht
    linarith [hAr x hx,hAr c hc]
  have hPsub : (P:Set ℝ)⊆renScalarGenerated (A:Set ℝ) 1 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Or.inr ⟨y,hy,c,hc,Or.inr (Or.inl rfl)⟩
  have hζ (k:ℕ) (hk:k≤n) :
      ∀ x:ℝ, |x|≤ (δ^(q^k/(M+b)))^M →
      ∃ a∈renScalarGenerated (P:Set ℝ) (j+N),
        |x-a|≤ (δ^(q^k/(M+b)))^(M+b) := by
    let t := q^k/(M+b)
    let ζ := δ^t
    have ht : 0<t := by positivity
    have ht1 : t≤1 := (div_le_one hMb).mpr
      ((pow_le_one₀ hq.le hq1).trans (by linarith))
    have hqk : q^n≤q^k := by
      rw [←Real.rpow_natCast,←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hq hq1 (by exact_mod_cast hk)
    have hτt : τ≤t := div_le_div_of_nonneg_right hqk hMb.le
    have hζ0 : 0<ζ := Real.rpow_pos_of_pos hδ _
    have hδζ : δ≤ζ := by
      calc
        δ = δ^(1:ℝ) := (Real.rpow_one δ).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ht1
    have hζd : ζ≤d0 := by
      have H := hsmall δ hδ hδd'
      rw [Real.rpow_neg hδ.le] at H
      have H' := (inv_le_inv₀ hd0 (Real.rpow_pos_of_pos hδ τ)).mp H
      exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hτt).trans H'
    have hcount : ζ^(-(κ/2))≤(renBSGBallNum ζ (P:Set ℝ):ℝ) := by
      have hc := hAc ζ hδζ
      unfold P
      rw [renHe_translate_ballNum ζ c A]
      apply le_trans _ hc
      have he' : e≤t*κ/2 := by dsimp [e]; gcongr
      have hh := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he'
      calc
        ζ^(-(κ/2)) = δ^(t*(-(κ/2))) := by unfold ζ; rw [←Real.rpow_mul hδ.le]
        _ = δ^(t*κ/2)*ζ^(-κ) := by
          unfold ζ
          rw [←Real.rpow_mul hδ.le,←Real.rpow_add hδ]
          congr 1
          ring
        _ ≤ δ^e*ζ^(-κ) := mul_le_mul_of_nonneg_right hh (by positivity)
    have hg := hsegment ζ hζ0 (hζd.trans (min_le_left _ _)) P hP hcount
    exact huniform (P:Set ℝ) j ζ hζ0 (hζd.trans (min_le_right _ _)) hg
  intro w hw
  obtain ⟨a,ha,he'⟩ := hstitch (P:Set ℝ) (j+N) δ hδ hδ1 hζ w hw
  exact ⟨a,renHe_generated_stage_sub (A:Set ℝ) (P:Set ℝ) 1 hPsub _ ha,he'⟩

end
end Falconer
