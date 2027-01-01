import Falconer.RenProjectedWedgeMean
import Falconer.RenWedgeNearPlane
import Falconer.RenKakeyaCube

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Count every original tuple whose entries lie in a tested subset.
The original tuple map stays injective even if projected coordinates
coincide. -/
theorem ren_tuple_label_card (A : Finset X) (n : ℕ) :
    ∃ V : Finset (Fin n→X), V.card=A.card^n ∧ ∀ v∈V,∀ i,v i∈A := by
  let f : (Fin n→A)→(Fin n→X) := fun v i=>v i
  have hf : Function.Injective f := by
    intro v w he
    funext i
    exact Subtype.ext (congrFun he i)
  let V := Finset.univ.map (⟨f,hf⟩ : (Fin n→A) ↪ (Fin n→X))
  refine ⟨V,?_,?_⟩
  · simp [V,Fintype.card_fun]
  · intro v hv i
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hv
    exact (z i).property

theorem ren_projected_wedge_energy_nonneg
    (δ β : ℝ) (hδ : 0<δ) (n : ℕ) (x : X→E) (u : E) :
    0≤renProjectedWedgeEnergy δ β n x u := by
  unfold renProjectedWedgeEnergy
  exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Real.rpow_nonneg
    (hδ.le.trans (le_max_left _ _)) _

/-- Every original tuple in a candidate projected affine rank-k
plate makes a quantitatively small projected true wedge. Thus the
energy controls the count of original labels in that plate, before
any projection deduplication. -/
theorem ren_projected_wedge_plate_count
    (δ β K R : ℝ) (hδ : 0<δ) (hβ : 0≤β) (hK : 0<K) (hR : 1≤R)
    (k : ℕ) (x : X→E) (u : E) (hu : ‖u‖=1)
    (hbound : ∀ p,‖x p‖≤R/2)
    (henergy : renProjectedWedgeEnergy δ β (k+1) x u≤K*(Fintype.card X:ℝ)^(k+2))
    (c : E) (W : Submodule ℝ E) (hW : Module.finrank ℝ W=k)
    (r : ℝ) (hr : δ≤r) (hr1 : r≤1) :
    let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
    let A := Finset.univ.filter fun p : X=>‖Wᗮ.orthogonalProjection (renPerpendicular u (x p)-c)‖≤r
    (A.card:ℝ)^(k+2)≤K*(Fintype.card X:ℝ)^(k+2)*H^β*r^(β/2) := by
  let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
  let A := Finset.univ.filter fun p : X=>‖Wᗮ.orthogonalProjection (renPerpendicular u (x p)-c)‖≤r
  have hr0 := hδ.trans_le hr
  have hH : 1≤H := le_max_left _ _
  have hH0 : 0<H := by linarith
  obtain ⟨V,hV,hVa⟩ := ren_tuple_label_card A (k+1)
  have hwedge (p : X) (hp : p∈A) (v : Fin (k+1)→X) (hv : v∈V) :
      renWedgeMagnitude (fun i=>renPerpendicular u (x (v i)-x p))≤H*Real.sqrt r := by
    let z := fun i=>renPerpendicular u (x (v i)-x p)
    have hz (i : Fin (k+1)) : ‖z i‖≤R := by
      change ‖renPerpendicular u (x (v i)-x p)‖≤R
      have hxx : ‖x (v i)-x p‖≤R := (norm_sub_le (x (v i)) (x p)).trans (show ‖x (v i)‖+‖x p‖≤R by linarith [hbound (v i),hbound p])
      exact (renPerpendicular_unit_contraction u (x (v i)-x p) hu).trans hxx
    have hnear (i : Fin (k+1)) : ‖Wᗮ.orthogonalProjection (z i)‖≤2*r := by
      change ‖Wᗮ.orthogonalProjection (renPerpendicular u (x (v i)-x p))‖≤2*r
      rw [←renPerpendicular_sub,show renPerpendicular u (x (v i))-renPerpendicular u (x p)=
        (renPerpendicular u (x (v i))-c)-(renPerpendicular u (x p)-c) by abel,map_sub]
      exact (norm_sub_le _ _).trans (by linarith [(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp (hVa v hv i)).2])
    have hh := ren_wedge_near_rank_plane z W (by omega) R (2*r) hR (by positivity) hz hnear
    change renWedgeMagnitude z≤_
    apply hh.trans
    rw [show (R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(2*(2*r)/R))=
      ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R)))*r by ring,
      Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hδH : δ≤H*Real.sqrt r := by
    have hsq : (Real.sqrt r)^2=r := Real.sq_sqrt hr0.le
    have hh : r≤Real.sqrt r := by nlinarith [Real.sqrt_nonneg r]
    exact hr.trans (hh.trans (by simpa using mul_le_mul_of_nonneg_right hH (Real.sqrt_nonneg r)))
  have hcost : 0<H*Real.sqrt r := by positivity
  have hsum : (A.card:ℝ)^(k+2)*(H*Real.sqrt r)^(-β)≤renProjectedWedgeEnergy δ β (k+1) x u := by
    unfold renProjectedWedgeEnergy
    calc
      _ = ∑ p∈A,∑ v∈V,(H*Real.sqrt r)^(-β) := by
        simp only [Finset.sum_const,nsmul_eq_mul,hV,Nat.cast_pow]
        rw [show k+2=k+1+1 by omega,pow_succ]
        ring
      _ ≤ ∑ p∈A,∑ v∈V,(max δ (renWedgeMagnitude (fun i=>renPerpendicular u (x (v i)-x p))))^(-β) :=
        Finset.sum_le_sum fun p hp=>Finset.sum_le_sum fun v hv=>
          Real.rpow_le_rpow_of_nonpos (hδ.trans_le (le_max_left _ _)) (max_le hδH (hwedge p hp v hv)) (neg_nonpos.mpr hβ)
      _ ≤ ∑ p∈A,∑ v : Fin (k+1)→X,(max δ (renWedgeMagnitude (fun i=>renPerpendicular u (x (v i)-x p))))^(-β) :=
        Finset.sum_le_sum fun p _=>Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _=>Real.rpow_nonneg (hδ.le.trans (le_max_left _ _)) _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _=>Finset.sum_nonneg fun v _=>Real.rpow_nonneg (hδ.le.trans (le_max_left _ _)) _)
  have hh := mul_le_mul_of_nonneg_right (hsum.trans henergy) (Real.rpow_nonneg hcost.le β)
  rw [mul_assoc,←Real.rpow_add hcost,neg_add_cancel,Real.rpow_zero,mul_one] at hh
  rw [Real.mul_rpow hH0.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,←Real.rpow_mul hr0.le] at hh
  rw [show (1/2:ℝ)*β=β/2 by ring] at hh
  change (A.card:ℝ)^(k+2)≤K*(Fintype.card X:ℝ)^(k+2)*H^β*r^(β/2)
  exact hh.trans_eq (by ring)

end
end Falconer
