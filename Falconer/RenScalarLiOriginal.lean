import Falconer.RenScalarLiContradiction
import Falconer.RenScalarCellSameWidth
import Falconer.RenScalarMultiplierLocalize

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 2000000
variable {ι ω : Type*} [Fintype ι] [Fintype ω]

def renLiCompressedEta (η B : ℝ) :=
  η/(7*((2*⌈2+B⌉+3).toNat:ℝ))
def renLiLocalizedEta (η B b r₀ : ℝ) :=
  renLiCompressedEta η B/(2*(4*B/(b*r₀)+2))

/-- The original finite law, including repeated labels and arbitrary
weights, has a strict collision gain under the independent real Li
growth theorem and explicit quantitative budgets. The sole geometric
reductions are exact half-open occupied-cell compression and a
relative-bin selection of weighted multiplier contributions. -/
theorem renLiCollision_original_flatten (w x : ι→ℝ) (u y : ω→ℝ)
    (hw : ∀i,0≤w i) (ht : ∑i,w i=1) (hu : ∀j,0≤u j) (hut : ∑j,u j≤1)
    (J : ℕ) {h η b B Bx r₀ ε κ σ F K : ℝ}
    (hh : 0<h) (hη : 0<η) (hη1 : η≤1) (hb : 0<b) (hb1 : b≤1)
    (hB : 1≤B) (hr₀ : 0<r₀) (hr₀1 : r₀<1) (hκ : 0<κ) (hF : 0<F) (hK : 2≤K)
    (H : ℕ) (hy : ∀j,|y j|≤B ∧ |y j|≤H ∧ (b≤|y j|→|(y j)⁻¹|≤H))
    (hx : ∀i,|x i|≤Bx) (hBx : Bx+h≤h^(-ε))
    (hFrostX : ∀r≥h,∀c,renFiniteBallMass w x r c≤F*r^κ)
    (hFrostA : ∀r≥h,∀c,renFiniteBallMass u y r c≤F*r^κ)
    (hE : 0<renCollisionMass w x h 0)
    (hnear : renFiniteBallMass u y b 0≤renLiCompressedEta η B/10)
    (hTail : let P := renScalarCells x h
      let W := fun k : ↥P=>renScalarCellWeight w x h k
      let a := fun k : ↥P=>h*((k:ℤ):ℝ)
      (((P.card:ℝ)*renDyadicWeightFloor J)^2) <
        renLiCollisionLambda (renLiLocalizedEta η B b r₀) J*renCollisionMass W a h 0)
    (hFrostXbudget : h^ε*(F*2^κ) ≤
      renLiCollisionRho (renLiLocalizedEta η B b r₀) b J*
        renLiCollisionLambda (renLiLocalizedEta η B b r₀) J / (2*renLiCollisionD b))
    (hFrostAbudget : h^ε*(F*2^κ)*B^κ ≤
      (renLiCollisionRho (renLiLocalizedEta η B b r₀) b J)^4/2*
        (renLiLocalizedEta η B b r₀/(110*(J+1:ℝ)^4)))
    (hSize : let P := renScalarCells x h
      let W := fun k : ↥P=>renScalarCellWeight w x h k
      let a := fun k : ↥P=>h*((k:ℤ):ℝ)
      50/(renLiCollisionLambda (renLiLocalizedEta η B b r₀) J*
        renCollisionMass W a h 0)≤h^(-(1-σ)-ε))
    (hKdouble : let P := renScalarCells x h
      let W := fun k : ↥P=>renScalarCellWeight w x h k
      let a := fun k : ↥P=>h*((k:ℤ):ℝ)
      let E := renCollisionMass W a h 0
      renSliceRuzsaCost 1*(renLiCollisionW H (renLiLocalizedEta η B b r₀) b E J)^2 ≤
        K*(renLiCollisionL (renLiLocalizedEta η B b r₀) b E J)^2)
    (hKratio : let P := renScalarCells x h
      let W := fun k : ↥P=>renScalarCellWeight w x h k
      let a := fun k : ↥P=>h*((k:ℤ):ℝ)
      let E := renCollisionMass W a h 0
      renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*
        (renLiCollisionW H (renLiLocalizedEta η B b r₀) b E J)^4 ≤
        K*(renLiCollisionL (renLiLocalizedEta η B b r₀) b E J)^4)
    (hLi : ∀ A X : Finset ℝ, A.Nonempty → X.Nonempty →
      (∀ a∈A,|a-1|<r₀) → (∀ x∈X,|x|≤h^(-ε)) →
      (∀ r≥h,h^ε*r^(-κ)≤(renBSGBallNum r (A:Set ℝ):ℝ)) →
      (∀ r≥h,h^ε*r^(-κ)≤(renBSGBallNum r (X:Set ℝ):ℝ)) →
      (renBSGBallNum h (X:Set ℝ):ℝ)≤h^(-(1-σ)-ε) →
      ∃ t∈A,h^(-ε)*(renBSGBallNum h (X:Set ℝ):ℝ)≤
        (renBSGBallNum h ((X:Set ℝ)+(X:Set ℝ)):ℝ)+
          renBSGBallNum h ((X:Set ℝ)+t • (X:Set ℝ)))
    (hKsmall : 2*K<h^(-ε)) :
    (∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0) <
      η*renCollisionMass w x h 0 := by
  by_contra! Hbad
  let P := renScalarCells x h
  let W := fun k : ↥P=>renScalarCellWeight w x h k
  let a := fun k : ↥P=>h*((k:ℤ):ℝ)
  let E := renCollisionMass W a h 0
  let ηc := renLiCompressedEta η B
  let ηl := renLiLocalizedEta η B b r₀
  let F' := F*2^κ
  have hD : 1≤(((2*⌈2+B⌉+3).toNat):ℝ) := by
    have H' := Int.ceil_nonneg (show 0≤2+B by linarith)
    exact_mod_cast (show 1≤(2*⌈2+B⌉+3).toNat by omega)
  have hηc : 0<ηc := by unfold ηc renLiCompressedEta; positivity
  have hηc1 : ηc≤1 := by
    unfold ηc renLiCompressedEta
    apply (div_le_one (by positivity)).mpr
    linarith [hD,hη1]
  have hηl : 0<ηl := by unfold ηl renLiLocalizedEta; positivity
  have hηl1 : ηl≤1 := by
    unfold ηl renLiLocalizedEta
    apply (div_le_one (by positivity)).mpr
    have H' : 0≤4*B/(b*r₀) := by positivity
    linarith [hηc1]
  have hW : ∀k,0≤W k := fun k=>renScalarCells_weight_nonneg w x h hw k
  have hWt : ∑k,W k=1 := renScalarCellCompression_total w x h ht
  have hE' : 0<E := by
    have H' := (renScalarCellCompression_self_compare w x hw hh).1
    change renCollisionMass w x h 0≤11*E at H'
    linarith
  have Hc := renScalarCellCompression_mixed_relative w x u y hw hu hh (by linarith) hη.le
    (fun j=>(hy j).1) Hbad
  change ηc*E≤∑j,u j*renCollisionMass (renPairWeight W) (renPairAffine a (y j)) h 0 at Hc
  obtain ⟨T,hTn,hTb,hTlocal,Hl⟩ := renAffineMultiplier_localize W a u y hW hWt hu hh
    hηc hb (by linarith) hr₀ hE' (fun j=>(hy j).1) hnear Hc
  let u' := fun j : ↥T=>u j
  let y' := fun j : ↥T=>y j
  have hu' : ∀j,0≤u' j := fun j=>hu j
  have hut' : ∑j,u' j≤1 := by
    have Hs : ∑j∈T,u j = ∑j : ↥T,u j := Finset.sum_subtype T (fun _=>Iff.rfl) _
    rw [←Hs]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun j _ _=>hu j)).trans hut
  have Hl' : ηl*E≤∑j,u' j*renCollisionMass (renPairWeight W) (renPairAffine a (y' j)) h 0 := by
    rw [←renAffineMultiplier_restrict W a u y hu T h]
    exact Hl
  have ha' (j : ↥T) : b≤|y' j| ∧ |y' j|≤B ∧ |y' j|≤H ∧ |(y' j)⁻¹|≤H :=
    ⟨(hTb j j.property).1,(hTb j j.property).2,(hy j).2.1,(hy j).2.2 (hTb j j.property).1⟩
  have hsupp (k : ↥P) : |a k|≤h^(-ε) := (renScalarCellCompression_support x hh hx k).trans hBx
  have hF' : 0<F' := by positivity
  have hFx (r : ℝ) (hr : h≤r) (c : ℝ) : renFiniteBallMass W a r c≤F'*r^κ := by
    apply (renScalarCellCompression_ball w x hw hh c).trans
    have H' := hFrostX (r+h) (by linarith) c
    apply H'.trans
    have H'' : (r+h)^κ≤(2*r)^κ := Real.rpow_le_rpow (by linarith) (by linarith) hκ.le
    exact (mul_le_mul_of_nonneg_left H'' hF.le).trans_eq (by rw [Real.mul_rpow (by norm_num) (hh.le.trans hr)]; ring)
  have hFy (r : ℝ) (hr : h≤r) (c : ℝ) : renFiniteBallMass u' y' r c≤F'*r^κ := by
    apply (renFiniteBallMass_restrict_le u y hu T r c).trans
    apply (hFrostA r hr c).trans
    have H' : 1≤(2:ℝ)^κ := Real.one_le_rpow (by norm_num) hκ.le
    unfold F'
    have HF : F≤F*2^κ := by simpa using mul_le_mul_of_nonneg_left H' hF.le
    exact mul_le_mul_of_nonneg_right HF (Real.rpow_nonneg (hh.le.trans hr) _)
  have Htail' : ((Fintype.card ↥P:ℝ)*renDyadicWeightFloor J)^2 <
      renLiCollisionLambda ηl J*E := by simpa [P,W,a,ηl,E] using hTail
  have HbudgetA : h^ε*F'*B^κ≤((renLiCollisionRho ηl b J)^2)^2/2*
      (ηl/(110*(J+1:ℝ)^4)) := by convert hFrostAbudget using 1 <;> dsimp [F',ηl] <;> ring
  have C := renLiCollision_local_flatten W a u' y' hW hWt hu' hut' J hh hηl hηl1 hb hb1 hB hr₀ hr₀1
    hκ hF' hK H ha' (fun i j=>hTlocal i i.property j j.property) hsupp
    (renScalarCellCompression_separated x hh) hFx hFy hE' Htail'
    hFrostXbudget HbudgetA hSize hKdouble hKratio hLi hKsmall
  exact (not_lt_of_ge Hl') C

end
end Falconer
