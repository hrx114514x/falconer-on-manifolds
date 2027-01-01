import Falconer.ActualLiteralNamedFullCarrier
import Falconer.ActualNamedFarOriginal
import Falconer.ActualIntrinsicSamePhaseFarPolynomial

open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- The actual stationary coefficient arrays on every original ambient
pair share the same angular symbol. They are zero off the admissible
pair domain and only use actual signed stationary supports there. -/
theorem actualLiteralFar_stationary_arrays
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i n j K : ℕ)
    (u : ActualLiteralLiftedEndpoint E V)
    (Ψ : ℝ×(E×E)→ℝ) (C : Set (FixedFrameMorseParameter E))
    (p : E×E→FixedFrameMorseParameter E) (X : Set (E×E))
    (cpos cneg : Fin K→FixedFrameMorseParameter E→(E→ℂ)→ℕ→ℂ)
    (hp : ∀ x∈X,p x∈C ∧ 0<(p x).1 ∧ 0<(p x).2.2.1)
    (hcrit : ∀ x∈X,∀ w:E,‖w‖=1→
      zoomAngularGradient Ψ (p x).1 ((w,(p x).2.1),(p x).2.2)=0→
      w=(ctx.direction x:E) ∨ w=-(ctx.direction x:E))
    (hphase : ∀ x∈X,∀ w : DirectionSphere E,
      ctx.phase (w,x.1)-ctx.phase (w,x.2)=((p x).1*(p x).2.2.1)*zoomInversePhase Ψ (p x) w)
    (D : FixedFrameMorseParameter E→ℝ)
    (hD : ∀ x∈X,ctx.distance x=D (p x))
    (hsupport : ∀ k p',p'∈C→∀ A r, ∃ w:E,‖w‖=1∧
      zoomAngularGradient Ψ p'.1 ((w,p'.2.1),p'.2.2)=0∧
      (cpos k p' A r≠0→w∈tsupport A)∧(cneg k p' A r≠0→ -w∈tsupport A))
    (Bc S B U : ℝ) (hBc : 0≤Bc) (hS : 1≤S)
    (hcoef : ∀ p'∈C,∀ A:E→ℂ,ContDiff ℝ ∞ A→
      (∀ w:E,‖w‖=1→∀ k≤j+j,‖iteratedFDeriv ℝ k A w‖≤S^k)→
      ∀ l k,k≤j→‖cpos l p' A k‖≤Bc*S^(k+k) ∧ ‖cneg l p' A k‖≤Bc*S^(k+k))
    (hampSmooth : ∀ x∈X,ContDiff ℝ ∞ (fun w:E=>u.symbol ctx a₀ t₀ a i (x.1,w)*conj (u.symbol ctx a₀ t₀ a i (x.2,w))))
    (hampJets : ∀ x∈X,∀ w:E,‖w‖=1→∀ k ≤ max (j+j) (2*(j+1)+n+3),
       ‖iteratedFDeriv ℝ k (fun w:E=>u.symbol ctx a₀ t₀ a i (x.1,w)*conj (u.symbol ctx a₀ t₀ a i (x.2,w))) w‖≤S^k)
    (hpoly : ∀ p'∈C,0<p'.1→0<p'.2.2.1→∀ A:E→ℂ, ContDiff ℝ ∞ A→∀ R q:ℝ,
      0<R→4*max 1 U≤R*D p'→0≤q→4*S^2/(R*D p')≤q→
      (∀ w:E,‖w‖=1→∀ k≤2*(j+1)+n+3,‖iteratedFDeriv ℝ k A w‖≤S^k)→
      ∀ t∈Icc (1/4:ℝ) 4,
      ‖(∫ w : DirectionSphere E,realPhaseExp (R*t*(p'.1*p'.2.2.1)) (zoomInversePhase Ψ p' w)*A w
          ∂(volume:Measure E).toSphere)-
       ∑ l:FarStationaryIndex K j,farStationaryTerm n (farStationaryOrder l) R (D p')
         (farStationarySign l) t (farStationaryCoeff (fun l k=>cpos l p' A k) (fun l k=>cneg l p' A k) l)‖≤B*S^(n+3)*q^(j+1)) :
    ∃ A : E×E→FarStationaryIndex K j→ℂ,
      (∀ x,(∃ l,A x l≠0)→
        let amp := fun w:E=>u.symbol ctx a₀ t₀ a i (x.1,w)*conj (u.symbol ctx a₀ t₀ a i (x.2,w))
        (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp) ∧
      (∀ x l, ‖A x l‖≤Bc*S^(farStationaryOrder l+farStationaryOrder l)) ∧
      (∀ x∈X,∀ R q :ℝ,0<R→4*max 1 U≤R*ctx.distance x→0≤q→4*S^2/(R*ctx.distance x)≤q→∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u.symbol ctx a₀ t₀ a i) R t (volume:Measure E).toSphere x-
          ∑ l,farStationaryTerm n (farStationaryOrder l) R (ctx.distance x) (farStationarySign l) t (A x l)‖≤
          B*S^(n+3)*q^(j+1)) := by
  let amp := fun (x:E×E) (w:E)=>u.symbol ctx a₀ t₀ a i (x.1,w)*conj (u.symbol ctx a₀ t₀ a i (x.2,w))
  let A := fun x (l:FarStationaryIndex K j)=>if x∈X then
    farStationaryCoeff (fun l k=>cpos l (p x) (amp x) k) (fun l k=>cneg l (p x) (amp x) k) l else 0
  refine ⟨A,?_,?_,?_⟩
  · intro x hx
    obtain ⟨l,hl⟩ := hx
    have hxX : x∈X := by by_contra h; exact hl (by simp [A,h])
    obtain ⟨w,hw,hc,hp',hn'⟩ := hsupport l.1 (p x) (hp x hxX).1 (amp x) l.2.2
    have H := hcrit x hxX w hw hc
    have hs : w∈tsupport (amp x) ∨ -w∈tsupport (amp x) := by
      by_cases h : l.2.1
      · left; apply hp'; simpa [A,hxX,farStationaryCoeff,h] using hl
      · right; apply hn'; simpa [A,hxX,farStationaryCoeff,h] using hl
    rcases H with h|h <;> rw [h] at hs <;> simpa [amp,or_comm] using hs
  · intro x l
    by_cases hx : x∈X
    · have H := hcoef (p x) (hp x hx).1 (amp x) (hampSmooth x hx)
        (fun w hw k hk=>hampJets x hx w hw k (hk.trans (le_max_left _ _))) l.1 l.2.2 (by omega)
      by_cases h:l.2.1
      · simpa [A,hx,farStationaryOrder,farStationaryCoeff,h] using H.1
      · simpa [A,hx,farStationaryOrder,farStationaryCoeff,h] using H.2
    · simp [A,hx]; positivity
  · intro x hx R q hR hfreq hq hqs t ht
    rw [hD x hx] at hfreq hqs ⊢
    have heq : shellOriginalInternalAngular ctx.phase (u.symbol ctx a₀ t₀ a i) R t (volume:Measure E).toSphere x=
      ∫ w : DirectionSphere E,realPhaseExp (R*t*((p x).1*(p x).2.2.1)) (zoomInversePhase Ψ (p x) w)*amp x w
        ∂(volume:Measure E).toSphere := by
      unfold shellOriginalInternalAngular
      apply integral_congr_ae
      filter_upwards [] with w
      rw [hphase x hx w]
      unfold realPhaseExp amp
      push_cast
      ring
    rw [heq]
    simpa [A,hx] using hpoly (p x) (hp x hx).1 (hp x hx).2.1 (hp x hx).2.2 (amp x) (hampSmooth x hx) R q hR hfreq hq hqs
      (fun w hw k hk=>hampJets x hx w hw k (hk.trans (le_max_right _ _))) t ht

end
end Falconer
