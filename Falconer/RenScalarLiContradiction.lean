import Falconer.RenScalarLiConfiguration

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 2000000
variable {ι ω : Type*} [Fintype ι] [Fintype ω]

/-- The actual normalized weighted collision improves under the
independent Li real sum-product theorem, whenever the explicit
numerical budgets hold. The theorem's only deep input is the local
instance of Li's Theorem 1.4, not a Fourier or interval-density hook. -/
theorem renLiCollision_local_flatten
    (w x : ι→ℝ) (u a : ω→ℝ)
    (hw : ∀i,0≤w i) (ht : ∑i,w i=1) (hu : ∀j,0≤u j) (hut : ∑j,u j≤1)
    (J : ℕ) {h η b B r₀ ε κ σ F K : ℝ}
    (hh : 0<h) (hη : 0<η) (hη1 : η≤1) (hb : 0<b) (hb1 : b≤1)
    (hB : 1≤B) (hr₀ : 0<r₀) (hr₀1 : r₀<1) (hκ : 0<κ) (hF : 0<F) (hK : 2≤K)
    (H : ℕ) (ha : ∀j,b≤|a j| ∧ |a j|≤B ∧ |a j|≤H ∧ |(a j)⁻¹|≤H)
    (hlocal : ∀i j, |a i/a j-1|<r₀)
    (hx : ∀i,|x i|≤h^(-ε))
    (hsep : ∀i j,i≠j→h≤|x i-x j|)
    (hFrostX : ∀r≥h,∀c,renFiniteBallMass w x r c≤F*r^κ)
    (hFrostA : ∀r≥h,∀c,renFiniteBallMass u a r c≤F*r^κ)
    (hE : 0<renCollisionMass w x h 0)
    (hTail : ((Fintype.card ι:ℝ)*renDyadicWeightFloor J)^2 <
      renLiCollisionLambda η J*renCollisionMass w x h 0)
    (hFrostXbudget : h^ε*F ≤
      renLiCollisionRho η b J*renLiCollisionLambda η J/(2*renLiCollisionD b))
    (hFrostAbudget : h^ε*F*B^κ ≤
      (renLiCollisionRho η b J^2)^2/2*(η/(110*(J+1:ℝ)^4)))
    (hSize : 50/(renLiCollisionLambda η J*renCollisionMass w x h 0)≤h^(-(1-σ)-ε))
    (hKdouble : renSliceRuzsaCost 1*(renLiCollisionW H η b (renCollisionMass w x h 0) J)^2 ≤
      K*(renLiCollisionL η b (renCollisionMass w x h 0) J)^2)
    (hKratio : renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*
      (renLiCollisionW H η b (renCollisionMass w x h 0) J)^4 ≤
      K*(renLiCollisionL η b (renCollisionMass w x h 0) J)^4)
    (hLi : ∀ A X : Finset ℝ, A.Nonempty → X.Nonempty →
      (∀ a∈A,|a-1|<r₀) → (∀ x∈X,|x|≤h^(-ε)) →
      (∀ r≥h,h^ε*r^(-κ)≤(renBSGBallNum r (A:Set ℝ):ℝ)) →
      (∀ r≥h,h^ε*r^(-κ)≤(renBSGBallNum r (X:Set ℝ):ℝ)) →
      (renBSGBallNum h (X:Set ℝ):ℝ)≤h^(-(1-σ)-ε) →
      ∃ t∈A,h^(-ε)*(renBSGBallNum h (X:Set ℝ):ℝ)≤
        (renBSGBallNum h ((X:Set ℝ)+(X:Set ℝ)):ℝ)+
          renBSGBallNum h ((X:Set ℝ)+t • (X:Set ℝ)))
    (hKsmall : 2*K<h^(-ε)) :
    (∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (a j)) h 0) <
      η*renCollisionMass w x h 0 := by
  by_contra! Hbad
  obtain ⟨A,X,hAn,hXn,hAone,hAr,hXr,hAcover,hXcover,hXsize,hXpos,hGood⟩ :=
    renLiCollision_configuration w x u a hw ht hu hut J hh hη hη1 hb hb1 hB hr₀ hr₀1
      hκ hF hK H ha hlocal hx hsep hFrostX hFrostA hE hTail Hbad
      hFrostXbudget hFrostAbudget hSize hKdouble hKratio
  obtain ⟨t,ht,Hgrowth⟩ := hLi A X hAn hXn hAr hXr hAcover hXcover hXsize
  have H1 := hGood 1 hAone
  simp only [one_smul] at H1
  have H2 := hGood t ht
  have H' := Hgrowth.trans (add_le_add H1 H2)
  have Hlt := mul_lt_mul_of_pos_right hKsmall hXpos
  nlinarith

end
end Falconer
