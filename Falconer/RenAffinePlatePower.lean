import Falconer.RenAffinePlateSum
import Falconer.RenBushSelection

/-! Final affine plate bound on the actual high-degree point subset.
The dyadic-depth factor is kept at κ=1 and all incidence counts are
from the same original finite relation. -/
namespace Falconer
noncomputable section
open Set Finset
variable {d : ℕ} {α β W : Type*} [DecidableEq α] [DecidableEq β]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def renPlatePointBand (P : Finset α) (x : α → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (h : EuclideanSpace ℝ (Fin d))
    (r : ℝ) : Finset α := by
  classical
  exact P.filter fun p => ‖L (x p-h)‖ ≤ r

/-- The counted band incidences are exactly the incidence relation
used by the bush selection, restricted only to the actual point band. -/
theorem renPlateBandEdges_bushInc (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (x : α → EuclideanSpace ℝ (Fin d)) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W)
    (h : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ((renPlateBandEdges P T E x L h r).card:ℝ) =
      ∑ t∈T, ((P.filter fun p => (p,t)∈E ∧ ‖L (x p-h)‖≤r).card:ℝ) := by
  classical
  have he : renPlateBandEdges P T E x L h r =
      bsgEdges (renPlatePointBand P x L h r) T (fun p t => (p,t)∈E) := by
    ext pt
    rcases pt with ⟨p,t⟩
    constructor
    · intro hp
      obtain ⟨he,hp',ht',hb⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hp',hb⟩,ht'⟩,he⟩
    · intro hp
      obtain ⟨hpt,he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp',ht'⟩ := Finset.mem_product.mp hpt
      obtain ⟨hp'',hb⟩ := Finset.mem_filter.mp hp'
      exact Finset.mem_filter.mpr ⟨he,hp'',ht',hb⟩
  rw [he,← renBushInc,renBushInc_cols]
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  congr 1
  ext p
  simp only [renPlatePointBand,Finset.mem_filter]
  tauto
/-- The power-normalized incidence bound for an actual dyadic mesh. The
original tube hypothesis has the manuscript's δ^-ε factor. Width>1
is supplied by the trivial full-family count. -/
theorem renPlate_affine_incidence_dyadic {r : ℝ} (N : ℕ)
    (δ : ℝ) (hδeq : δ=(2:ℝ)^(-(N:ℝ))) (hrδ : δ≤r)
    (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v : β → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (hL : ‖L‖≤1)
    (hv : ∀ t∈T, ‖v t‖≤1) (H : ℕ)
    (hInc : ∀ t∈T, ∀ p∈P, (p,t)∈E → ∃ s : ℝ,
      |s| ≤ 1 ∧ ‖x p-(b t+s • v t)‖ ≤ (H:ℝ)*δ)
    (A ε κ : ℝ) (hA : 1≤A) (hε : 0≤ε) (hκ : 0≤κ) (hκ1 : κ≤1)
    (hPlate : ∀ w : ℝ, 0<w → w≤1 →
      ((renPlateTubeBand T b v ((H:ℝ)*δ) L h w).card:ℝ)≤
        A*δ^(-ε)*(T.card:ℝ)*w^κ) :
    ((renPlateBandEdges P T E x L h r).card:ℝ) ≤
      renPlateCellConstant d H*(2*(H:ℝ)+3)*A*(T.card:ℝ)*
        δ^(-1-ε)*r^κ*(1+2*(N:ℝ)) := by
  have hδ : 0<δ := by rw [hδeq]; positivity
  have hδ1 : δ≤1 := by
    rw [hδeq,← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hJ : 1≤r*(2:ℝ)^N := by
    calc
      _ = δ*(2:ℝ)^N := by
        rw [hδeq,← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ)<2),neg_add_cancel,Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right hrδ (by positivity)
  let K := A*δ^(-ε)*(T.card:ℝ)
  have hK : (T.card:ℝ)≤K := by
    have hpow : 1≤δ^(-ε) := by
      rw [← Real.rpow_zero δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have hh : 1≤A*δ^(-ε) := one_le_mul_of_one_le_of_one_le hA hpow
    simpa [K] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) T.card)
  have hK0 : 0≤K := (Nat.cast_nonneg _).trans hK
  have hp := renPlate_affine_incidence hδ hδ1 hrδ P T E x hinj b v h L hL hv H N hJ hInc
    K κ hK0 hκ hκ1 (renPlateTubeBand_all_widths T b v ((H:ℝ)*δ) L h K κ hK hκ hPlate)
  apply hp.trans
  let C := renPlateCellConstant d H
  let M : ℝ := 2*(H:ℝ)+3
  have hC : 0≤C := by dsimp [C,renPlateCellConstant]; positivity
  have hM : 1≤M := by dsimp [M]; linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hr : 0<r := hδ.trans_le hrδ
  have hMκ : M^κ≤M := by
    have h := Real.rpow_le_rpow_of_exponent_le hM hκ1
    simpa using h
  have h2κ : (2:ℝ)^κ≤2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hκ1
  change (C/δ)*K*(M*r)^κ*(1+(N:ℝ)*2^κ) ≤
      C*M*A*(T.card:ℝ)*δ^(-1-ε)*r^κ*(1+2*(N:ℝ))
  rw [Real.mul_rpow (by linarith : 0≤M) hr.le]
  calc
    _ ≤ (C/δ)*K*(M*r^κ)*(1+2*(N:ℝ)) := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hMκ (Real.rpow_nonneg hr.le _)
      · nlinarith [mul_le_mul_of_nonneg_left h2κ (Nat.cast_nonneg (α:=ℝ) N)]
      · positivity
      · positivity
    _ = _ := by
      dsimp [K]
      rw [show -1-ε=(-1:ℝ)+(-ε) by ring,Real.rpow_add hδ,Real.rpow_neg_one,div_eq_mul_inv]
      ring

end
end Falconer
