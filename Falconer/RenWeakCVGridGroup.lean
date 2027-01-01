import Falconer.RenNearLoss
import Falconer.RenNearPoints
import Falconer.RenWeakCVNetPacking

namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace
open Classical
set_option maxHeartbeats 2500000

variable {n l R h : ℕ} {ι : Type*}

def renWeakSplitCoords (G : RenKakeyaSpace (n+2+l) → (Fin (n+2+l) → ℝ))
    (x : RenKakeyaSpace (n+2+l)) : RenNearCoord n l → ℝ :=
  fun j => G x (finSumFinEquiv j)

theorem renWeakSplitCoords_injective (G : RenKakeyaSpace (n+2+l) → (Fin (n+2+l) → ℝ))
    (hG : Function.Injective G) : Function.Injective (renWeakSplitCoords G) := by
  intro x y hh
  apply hG
  funext i
  exact congrFun hh (finSumFinEquiv.symm i) |> fun he => by
    simpa [renWeakSplitCoords] using he

/-- A chart from one true net group, with all point/tube hits and the
original separation packing bound, pays the complete near-axis grid
count, including the independent epsilon loss. -/
theorem renWeakCV_chart_grid
    (P : Finset (RenKakeyaSpace (n+2+l))) (T U : Fin (n+2) → Finset ι)
    (a v : ι → RenKakeyaSpace (n+2+l))
    (G : RenKakeyaSpace (n+2+l) →L[ℝ] (Fin (n+2+l) → ℝ))
    {C δ η W : ℝ} (hW : 1≤W) (hC : 0<C) (hδ : 0<δ) (hη : 0<η) (hR : 2≤R)
    (hRh : 1≤δ*(R:ℝ)^h)
    (hstep : renGridStepFactor n (13^(n+1+l)) ≤ (R:ℝ≥0∞)^η)
    (hG : Function.Injective G)
    (hU : ∀ i, U i ⊆ T i)
    (hbound : ∀ p∈P, ‖G p‖≤C)
    (hs : ∀ i t, t∈U i → ∀ j ≠ Fin.castAdd l i, (R:ℝ)*|G (v t) j|≤|G (v t) (Fin.castAdd l i)|)
    (hhit : ∀ p∈P, ∀ i, ∃ t∈U i, ∃ τ : ℝ, ∀ j, |G p j-(G (a t) j+τ*G (v t) j)|≤2*C*W*δ)
    (hpack : ∀ Q : Finset (RenKakeyaSpace (n+2+l)), Q ⊆ P →
      ∀ z : Fin (n+2+l) → ℝ, ∀ w : ℝ, 0≤w →
      (∀ p∈Q, ∀ i, |G p i-z i|≤w) → (Q.card:ℝ)≤(2*(((n+2+l:ℕ):ℝ)*w)/δ+1)^(n+2+l)) :
    (P.card:ℝ≥0∞) ≤
      ENNReal.ofReal (((4*((n+2+l:ℕ):ℝ)*C*W+1)^(n+2+l))+1)*
        ((R:ℝ≥0∞)^h)^η * renGridWeight T := by
  let β := 2*C*W*δ
  have hβ : 0<β := by
    dsimp [β]
    have : 0<W := by linarith
    positivity
  let g := renWeakSplitCoords G
  have hg : Function.Injective g := renWeakSplitCoords_injective G hG
  let P' := P.image g
  have hPcard : P'.card=P.card := Finset.card_image_of_injective P hg
  let o : RenNearCoord n l → ℝ := fun _ => -C
  let A : ι → RenNearCoord n l → ℝ := fun t => g (a t)
  let V : ι → RenNearCoord n l → ℝ := fun t => g (v t)
  have hGnorm (p : RenKakeyaSpace (n+2+l)) (hp : p∈P) (j : RenNearCoord n l) : |g p j|≤C := by
    have hh : |g p j| ≤ ‖G p‖ := by
      simpa [g,renWeakSplitCoords,Real.norm_eq_abs] using (norm_le_pi_norm (G p) (finSumFinEquiv j))
    exact hh.trans (hbound p hp)
  have hroot : ∀ p∈P', p∈renNearBox (renNearOrigin o β h ([] : RenNearPath n l R)) (renNearSide β h R 0) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    intro j
    have hn := abs_le.mp (hGnorm x hx j)
    change -C≤g x j ∧ g x j≤ -C+β*(R:ℝ)^h
    have hh := mul_le_mul_of_nonneg_left hRh (by positivity : 0≤2*C*W)
    have hwC := mul_le_mul_of_nonneg_left hW (by positivity : 0≤2*C)
    dsimp [β]
    constructor <;> nlinarith [hn.1,hn.2]
  have hvalid : ∀ p∈P', ∀ i, ∃ t∈U i, p∈renNearTube (A t) (V t) β := by
    intro p hp i
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t,ht,τ,hτ⟩ := hhit x hx i
    exact ⟨t,ht,τ,fun j=>hτ (finSumFinEquiv j)⟩
  have hs' : ∀ i t, t∈U i → ∀ j ≠ Sum.inl i, (R:ℝ)*|V t j|≤|V t (Sum.inl i)| := by
    intro i t ht j hj
    exact hs i t ht (finSumFinEquiv j) (fun he=>hj (finSumFinEquiv.injective he))
  let K : ℝ := (4*((n+2+l:ℕ):ℝ)*C*W+1)^(n+2+l)
  let M := ⌈K⌉₊
  have hK : 0≤K := by dsimp [K]; positivity
  have hM : (M:ℝ)≤K+1 := (Nat.ceil_lt_add_one hK).le
  have hcap (path : RenNearPath n l R) (hp : path.length=h) :
      (renNearPoints P' o β h path).card≤M := by
    let Q := P.filter (fun p => g p∈renNearBox (renNearOrigin o β h path) (renNearSide β h R path.length))
    have hQ : Q⊆P := Finset.filter_subset _ _
    have he : Q.image g = renNearPoints P' o β h path := by
      ext y
      simp only [Q,renNearPoints,P',Finset.mem_image,Finset.mem_filter]
      constructor
      · rintro ⟨p,⟨hp,hc⟩,rfl⟩
        exact ⟨⟨p,hp,rfl⟩,hc⟩
      · rintro ⟨⟨p,hp,rfl⟩,hc⟩
        exact ⟨p,⟨hp,hc⟩,rfl⟩
    let z : Fin (n+2+l) → ℝ := fun i => renNearOrigin o β h path (finSumFinEquiv.symm i)
    have hz (p : RenKakeyaSpace (n+2+l)) (hp' : p∈Q) (i : Fin (n+2+l)) : |G p i-z i|≤β := by
      have hh := (Finset.mem_filter.mp hp').2 (finSumFinEquiv.symm i)
      rw [hp] at hh
      simp only [renNearSide,Nat.sub_self,pow_zero,mul_one] at hh
      change renNearOrigin o β h path (finSumFinEquiv.symm i) ≤ g p (finSumFinEquiv.symm i) ∧
        g p (finSumFinEquiv.symm i)≤renNearOrigin o β h path (finSumFinEquiv.symm i)+β at hh
      simp only [g,renWeakSplitCoords,Equiv.apply_symm_apply] at hh
      exact abs_le.mpr ⟨by dsimp [z]; linarith [hh.1],by dsimp [z]; linarith [hh.2]⟩
    have hc := hpack Q hQ z β hβ.le hz
    have hk : (Q.card:ℝ)≤K := by
      apply hc.trans_eq
      dsimp [K,β]
      congr 1
      field_simp <;> ring
    rw [← he,Finset.card_image_of_injective _ hg]
    exact_mod_cast hk.trans (Nat.le_ceil K)
  have hpc := renNearPointCount P' o β β h U A V hβ (by omega : 1≤R) hvalid M hcap h [] (by simp)
  have he : renNearPoints P' o β h ([] : RenNearPath n l R) = P' := by
    ext p
    simp only [renNearPoints,Finset.mem_filter]
    exact ⟨fun hp=>hp.1,fun hp=>⟨hp,hroot p hp⟩⟩
  rw [he,hPcard] at hpc
  have hle := renNearActualLeaves_bound o β β h U A V hβ le_rfl (by omega : 1≤R) hs'
  have ht : renGridWeight U≤renGridWeight T := by
    unfold renGridWeight
    exact Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow
      (by exact_mod_cast Finset.card_le_card (hU i)) (by positivity)
  have hM' : (M:ℝ≥0∞)≤ENNReal.ofReal (K+1) := by exact_mod_cast ENNReal.ofReal_le_ofReal hM
  calc
    _ ≤ (M:ℝ≥0∞)*renGridLeafHits (renNearActualFamilies o β β h U A V) h [] := hpc
    _ ≤ (M:ℝ≥0∞)*((renGridStepFactor n (13^(n+1+l)))^h*renGridWeight U) := mul_le_mul_left' hle _
    _ ≤ ENNReal.ofReal (K+1)*(((R:ℝ≥0∞)^h)^η*renGridWeight T) :=
      mul_le_mul' hM' (mul_le_mul' (renNear_ratio_loss n l R h hstep) ht)
    _ = _ := by rw [mul_assoc]

end
end Falconer
