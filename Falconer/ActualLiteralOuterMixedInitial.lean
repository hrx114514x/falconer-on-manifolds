import Falconer.ActualLiteralOuterLiftTransport
import Falconer.ActualOuterNamedAngular
import Falconer.ActualNamedShellReachedDrop
import Falconer.ActualLiteralHFinite
import Falconer.ActualLiteralNamedFullNear
import Falconer.ActualLiteralCanonicalSupport
open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- The genuine mixed outer A-word child is paid by the duplicated
literal starting H states of its two actual endpoint subwords.
Each self state uses the same endpoint/cap/chart twice, so its
persistent pair invariant is legitimate despite the independent
angular variables. Class-null complements are removed exactly. -/
theorem actualLiteralOuter_child_mixed_paid
    (ctx₁ ctx₂ : ActualLiteralNamedContext E d N)
    [IsFiniteMeasure ctx₁.measure] [IsFiniteMeasure ctx₂.measure]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (c i : ℕ) (hc:c≤N) (hq₁:0<ctx₁.q) (hq₂:0<ctx₂.q)
    (P Q : List (Fin d→Bool)) (hP:P.length=c) (hQ:Q.length=c)
    (u w : ActualLiteralLiftedEndpoint E V) (hWu:0<u.scale) (hWw:0<w.scale)
    (K₁ K₂ : Set E) (hK₁:MeasurableSet K₁) (hK₂:MeasurableSet K₂)
    (hsupp₁:∀ᵐ x ∂ctx₁.measure,x∈K₁) (hsupp₂:∀ᵐ x ∂ctx₂.measure,x∈K₂)
    {S : Set E} (hS:MeasurableSet S) (F G:E≃ᵐ E) {Ψ:ℝ×(E×E)→ℝ} {U:Set (ℝ×(E×E))}
    (hU:IsOpen U) (hΨ:ContDiffOn ℝ ∞ Ψ U) (e:ℝ)
    (hdom:∀ q∈sphere (0:E) 1,∀ x∈S,(e,(q,x))∈U)
    (hΦ₁:Measurable ctx₁.phase) (hΦ₂:Measurable ctx₂.phase)
    (hX:∀ x∈SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube P∩K₁,F x∈S)
    (hY:∀ y∈SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube Q∩K₂,G y∈S)
    (hP₁:∀ q:DirectionSphere E,∀ x∈SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube P∩K₁,
      ctx₁.phase (q,x)=e*Ψ (e,(q,F x)))
    (hP₂:∀ q:DirectionSphere E,∀ y∈SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube Q∩K₂,
      ctx₂.phase (q,y)=e*Ψ (e,(q,G y)))
    (hM₁:0<ctx₁.mass c) (hM₂:0<ctx₂.mass c)
    (hOuter₁:Measurable (actualLiteralOuterLiftSymbol ctx₁ c i u))
    (hOuter₂:Measurable (actualLiteralOuterLiftSymbol ctx₂ c i w))
    (hm₁:∀ j,Measurable ((u.childWord j).symbol ctx₁ c N c i))
    (hm₂:∀ j,Measurable ((w.childWord j).symbol ctx₂ c N c i))
    (hb₁:∀ j x (q:DirectionSphere E),‖(u.childWord j).symbol ctx₁ c N c i (x,q)‖≤1)
    (hb₂:∀ j x (q:DirectionSphere E),‖(w.childWord j).symbol ctx₂ c N c i (x,q)‖≤1)
    (C₁ C₂ : ℝ≥0∞)
    (hc₁:∀ j (q:DirectionSphere E),‖actualLiteralOuterReachedCoeff ctx₁ c i P u j q‖ₑ≤C₁)
    (hc₂:∀ j (q:DirectionSphere E),‖actualLiteralOuterReachedCoeff ctx₂ c i Q w j q‖ₑ≤C₂)
    (E₁ E₂ loss : ℝ)
    (hE₁:∀ j,ctx₁.fullEnergy (.lifted c N c N i P P (u.childWord j) (u.childWord j))≤((2:ℝ)^N)^E₁)
    (hE₂:∀ j,ctx₂.fullEnergy (.lifted c N c N i Q Q (w.childWord j) (w.childWord j))≤((2:ℝ)^N)^E₂)
    (hcharge:actualLiteralLiftedSplitCost u w C₁ C₂≤ENNReal.ofReal (((2:ℝ)^N)^loss)) :
    shellNamedH ctx₁.measure ctx₂.measure
      (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube P) (SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube Q)
      (ctx₁.mass c) (ctx₂.mass c) ctx₁.phase ctx₂.phase (actualLiteralOuterLiftSymbol ctx₁ c i u)
      (actualLiteralOuterLiftSymbol ctx₂ c i w) d ((2:ℝ)^c) ((2:ℝ)^N) ≤
      ENNReal.ofReal (((2:ℝ)^N)^((E₁+E₂)/2+loss)) := by
  let R := (2:ℝ)^N
  let X := SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube P∩K₁
  let Y := SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube Q∩K₂
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hself₁ (j:Fin (endpointWordSplits u.word).length) :
      shellNamedH ctx₁.measure ctx₁.measure X X (ctx₁.mass c) (ctx₁.mass c) ctx₁.phase ctx₁.phase
        ((u.childWord j).symbol ctx₁ c N c i) ((u.childWord j).symbol ctx₁ c N c i)
        d ((2:ℝ)^c) R≤ENNReal.ofReal (R^E₁) := by
    rw [show X=SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube P∩K₁ from rfl,
      ←shellNamedH_original_class_inter ctx₁.measure ctx₁.measure _ _ K₁ K₁ hsupp₁ hsupp₁]
    rw [←ENNReal.ofReal_toReal (shellNamedH_finite_of_sphereBound ctx₁.measure ctx₁.measure _ _ hM₁ hM₁
      ctx₁.phase ctx₁.phase _ _ (hb₁ j) (hb₁ j) d (P:=(2:ℝ)^c) (R:=R) (by positivity) hRp)]
    exact ENNReal.ofReal_le_ofReal (hE₁ j)
  have hself₂ (j:Fin (endpointWordSplits w.word).length) :
      shellNamedH ctx₂.measure ctx₂.measure Y Y (ctx₂.mass c) (ctx₂.mass c) ctx₂.phase ctx₂.phase
        ((w.childWord j).symbol ctx₂ c N c i) ((w.childWord j).symbol ctx₂ c N c i)
        d ((2:ℝ)^c) R≤ENNReal.ofReal (R^E₂) := by
    rw [show Y=SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube Q∩K₂ from rfl,
      ←shellNamedH_original_class_inter ctx₂.measure ctx₂.measure _ _ K₂ K₂ hsupp₂ hsupp₂]
    rw [←ENNReal.ofReal_toReal (shellNamedH_finite_of_sphereBound ctx₂.measure ctx₂.measure _ _ hM₂ hM₂
      ctx₂.phase ctx₂.phase _ _ (hb₂ j) (hb₂ j) d (P:=(2:ℝ)^c) (R:=R) (by positivity) hRp)]
    exact ENNReal.ofReal_le_ofReal (hE₂ j)
  have hMixed (j:Fin (endpointWordSplits u.word).length) (k:Fin (endpointWordSplits w.word).length) :
    shellNamedH ctx₁.measure ctx₂.measure X Y (ctx₁.mass c) (ctx₂.mass c) ctx₁.phase ctx₂.phase
      ((u.childWord j).symbol ctx₁ c N c i) ((w.childWord k).symbol ctx₂ c N c i)
      d ((2:ℝ)^c) R≤ENNReal.ofReal (R^((E₁+E₂)/2)) :=
    shellNamedH_mixed_pow_bound ctx₁.measure ctx₂.measure X Y (ctx₁.mass c) (ctx₂.mass c)
      ctx₁.phase ctx₂.phase hΦ₁ hΦ₂ _ _ (hm₁ j) (hm₂ k) d ((2:ℝ)^c) R hR (hself₁ j) (hself₂ k)
  have HH := shellNamedH_reached_blocks_drop
    (Finset.univ:Finset (Fin (endpointWordSplits u.word).length))
    (Finset.univ:Finset (Fin (endpointWordSplits w.word).length)) hS F G ctx₁.measure ctx₂.measure X Y
    ((suffixPhysicalCube_measurable _ _ _).inter hK₁) ((suffixPhysicalCube_measurable _ _ _).inter hK₂)
    hX hY hU hΨ e (ctx₁.mass c) (ctx₂.mass c) hdom ctx₁.phase ctx₂.phase
    (actualLiteralOuterLiftSymbol ctx₁ c i u) (actualLiteralOuterLiftSymbol ctx₂ c i w)
    (fun j=>(u.childWord j).symbol ctx₁ c N c i) (fun j=>(w.childWord j).symbol ctx₂ c N c i)
    (fun j q=>actualLiteralOuterReachedCoeff ctx₁ c i P u j q)
    (fun j q=>actualLiteralOuterReachedCoeff ctx₂ c i Q w j q)
    hΦ₁ hΦ₂ hOuter₁ hOuter₂ (fun j _=>hm₁ j) (fun j _=>hm₂ j)
    (fun j _=>hb₁ j) (fun j _=>hb₂ j) hP₁ hP₂
    (fun x hx q=>actualLiteralOuterLift_reached ctx₁ c i hq₁ hc P hP u hWu x hx.1 q)
    (fun y hy q=>actualLiteralOuterLift_reached ctx₂ c i hq₂ hc Q hQ w hWw y hy.1 q)
    d hRp (P:=(2:ℝ)^c) (by positivity) C₁ C₂ (ENNReal.ofReal (R^((E₁+E₂)/2)))
    (fun j _=>hc₁ j) (fun j _=>hc₂ j) (fun j _ k _=>hMixed j k)
  rw [shellNamedH_original_class_inter ctx₁.measure ctx₂.measure _ _ K₁ K₂ hsupp₁ hsupp₂]
  refine (show shellNamedH ctx₁.measure ctx₂.measure X Y (ctx₁.mass c) (ctx₂.mass c) ctx₁.phase ctx₂.phase
    (actualLiteralOuterLiftSymbol ctx₁ c i u) (actualLiteralOuterLiftSymbol ctx₂ c i w) d ((2:ℝ)^c) R≤
    actualLiteralLiftedSplitCost u w C₁ C₂*ENNReal.ofReal (R^((E₁+E₂)/2)) by
      simpa only [actualLiteralLiftedSplitCost,Finset.card_univ,Fintype.card_fin] using HH).trans ?_
  calc
    _ ≤ ENNReal.ofReal (R^loss)*ENNReal.ofReal (R^((E₁+E₂)/2)) := mul_le_mul_right' hcharge _
    _ = _ := by rw [←ENNReal.ofReal_mul (by positivity),←Real.rpow_add hRp,add_comm loss]
end
end Falconer
