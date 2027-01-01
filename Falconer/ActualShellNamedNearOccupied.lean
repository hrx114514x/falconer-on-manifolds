import Falconer.ActualShellNamedHighDirect
import Falconer.ActualNamedShellPhysicalNearCells
import Falconer.ActualGraphChildSplitBounded
import Falconer.ActualGraphChildNearPower
import Falconer.ActualNearIntegratedSplit
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators
namespace Falconer
noncomputable section
set_option maxHeartbeats 500000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The named physical angular state at a near split has exactly the
original near graph contribution and the remaining far integral,
with the genuine physical half-open children and same graph parameter
measure. The near exponent has zero additional direction cost. -/
theorem shellNamedH_physical_near_occupied {S : Set E} (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (a M₁ M₂ m : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hm : 0 < m)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X,Φ₁ (w,x)=a*Ψ (a,(w,F x)))
    (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y,Φ₂ (w,y)=a*Ψ (a,(w,G y)))
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (d : ℕ) {R P : ℝ} (hR : 0 < R) (hP : 0 < P)
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) {h : ℝ} (hh : 0 < h) (k : ℕ)
    (s₁ s₂ : Finset (Fin d→ℤ))
    (hs₁ : μ.restrict X=μ.restrict (⋃ i∈s₁,nearShellCell b o₁ h X i))
    (hs₂ : ν.restrict Y=ν.restrict (⋃ i∈s₂,nearShellCell b o₂ h Y i))
    (K H childScale R₀ I A₀ dstep loss₁ loss₂ : ℝ)
    (hK : 0≤K) (hH : 0≤H) (hcs : 0 < childScale) (hR₀ : 0 < R₀)
    (hscale : (R/P)^d=R₀^dstep*childScale)
    (hratio : m/(M₁*M₂)=R₀^(-2*I)) (hA₀ : A₀=I-dstep/2)
    (hcard₁ : (s₁.card:ℝ)≤R₀^(I+loss₁))
    (hcard₂ : (s₂.card:ℝ)≤R₀^(I+loss₂))
    (hchild : ∀ i∈s₁×ˢs₂, childScale*
      (∫ z, ‖actualGraphChild Ψ a R
        (shellGraphCellMeasure S F μ (nearShellCell b o₁ h X i.1))
        (shellGraphCellMeasure S G ν (nearShellCell b o₂ h Y i.2))
        (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) z/(m:ℂ)‖^2
        ∂actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere)))≤K*H) :
    let ρ := actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere))
    let C := fun (i : NearShellGridPair d) z => actualGraphChild Ψ a R
        (shellGraphCellMeasure S F μ (nearShellCell b o₁ h X i.1))
        (shellGraphCellMeasure S G ν (nearShellCell b o₂ h Y i.2))
        (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) z/(m:ℂ)
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R ≤ ENNReal.ofReal
      ((((2*k+1:ℕ)^(2*d):ℕ):ℝ)*R₀^(-2*A₀+loss₁+loss₂)*K*H+
      (R/P)^d*(m/(M₁*M₂))^2*‖∫ z,farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>C i z) ∂ρ‖) := by
  dsimp only
  let μS := shellGraphCellMeasure S F μ X
  let νS := shellGraphCellMeasure S G ν Y
  letI : IsFiniteMeasure μS := shellGraphCellMeasure_finite S hS F μ X
  letI : IsFiniteMeasure νS := shellGraphCellMeasure_finite S hS G ν Y
  let α := ((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere)
  let ρ := actualGraphParameterMeasure α
  letI : IsFiniteMeasure ρ := actualGraphParameterMeasure_finite α
  let A := fun i => shellGraphPhysicalRegion S F (nearShellCell b o₁ h X i)
  let B := fun i => shellGraphPhysicalRegion S G (nearShellCell b o₂ h Y i)
  let X' := ⋃ i∈s₁,nearShellCell b o₁ h X i
  let Y' := ⋃ i∈s₂,nearShellCell b o₂ h Y i
  let PX := shellGraphPhysicalRegion S F X'
  let QY := shellGraphPhysicalRegion S G Y'
  let u := shellGraphCellSymbol S F b₁
  let v := shellGraphCellSymbol S G b₂
  have hPA : PX=⋃ i∈s₁,A i := by ext x; simp [PX,X',A,shellGraphPhysicalRegion]
  have hQB : QY=⋃ i∈s₂,B i := by ext x; simp [QY,Y',B,shellGraphPhysicalRegion]
  have hA : ∀ i∈s₁,MeasurableSet (A i) := fun i _=>shellGraphPhysicalRegion_measurable S F (nearShellCell_measurable b o₁ hh hX i)
  have hB : ∀ i∈s₂,MeasurableSet (B i) := fun i _=>shellGraphPhysicalRegion_measurable S G (nearShellCell_measurable b o₂ hh hY i)
  have hAd : Set.PairwiseDisjoint (↑s₁) A := by
    intro i hi j hj hij
    exact (nearShellCell_pairwiseDisjoint b o₁ h X s₁ hi hj hij).preimage _
  have hBd : Set.PairwiseDisjoint (↑s₂) B := by
    intro i hi j hj hij
    exact (nearShellCell_pairwiseDisjoint b o₂ h Y s₂ hi hj hij).preimage _
  have hμPX : μS.restrict PX=μS := by
    calc
      _ = shellGraphCellMeasure S F μ X' := shellGraphCellMeasure_restrict_physical S hS F μ X X'
        (s₁.measurableSet_biUnion fun i _=>nearShellCell_measurable b o₁ hh hX i) (by
          intro x hx; obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx; exact hx'.1)
      _ = _ := by unfold shellGraphCellMeasure μS; rw [←hs₁]; rfl
  have hνQY : νS.restrict QY=νS := by
    calc
      _ = shellGraphCellMeasure S G ν Y' := shellGraphCellMeasure_restrict_physical S hS G ν Y Y'
        (s₂.measurableSet_biUnion fun i _=>nearShellCell_measurable b o₂ hh hY i) (by
          intro y hy; obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp hy; exact hy'.1)
      _ = _ := by unfold shellGraphCellMeasure νS; rw [←hs₂]; rfl
  have hμA (i) : μS.restrict (A i)=shellGraphCellMeasure S F μ (nearShellCell b o₁ h X i) :=
    shellGraphCellMeasure_restrict_nearCell b o₁ hh S hS F μ X hX i
  have hνB (i) : νS.restrict (B i)=shellGraphCellMeasure S G ν (nearShellCell b o₂ h Y i) :=
    shellGraphCellMeasure_restrict_nearCell b o₂ hh S hS G ν Y hY i
  have hu := shellGraphCellSymbol_measurable S F b₁ hb₁
  have hv := shellGraphCellSymbol_measurable S G b₂ hb₂
  have huB : ∀ q x, ‖u q x‖≤1 := fun q x => hB₁ (F.symm x) q
  have hvB : ∀ q x, ‖v q x‖≤1 := fun q x => hB₂ (G.symm x) q
  have hsum := actualGraphChild_split_bounded s₁ s₂ A B PX QY μS νS hPA hQB hA hB hAd hBd
    hU hΨ a R hdom u v hu hv huB hvB (fun _=>u) (fun _=>v)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _=>rfl)
  let C := fun (i : NearShellGridPair d) z => actualGraphChild Ψ a R (μS.restrict (A i.1)) (νS.restrict (B i.2))
    u v z/(m:ℂ)
  have hchild' (i : NearShellGridPair d) (hi : i∈s₁×ˢs₂) : childScale*(∫ z, ‖C i z‖^2 ∂ρ) ≤ K*H := by
    simpa only [C,hμA,hνB] using hchild i hi
  have hnear := actualGraphChild_near_power b o₁ o₂ hh k s₁ s₂ A B PX QY μS νS hU hΨ a R (M₁*M₂) m
    (mul_pos hM₁ hM₂) hm hdom u v (fun _=>u) (fun _=>v) (fun _=>hu) (fun _=>hv)
    (fun _=>huB) (fun _=>hvB) hsum α K H childScale R₀ I A₀ dstep loss₁ loss₂
    hK hH hcs hR₀ hratio hA₀ hcard₁ hcard₂ hchild'
  have hsplits := actualGraphChild_near_split b o₁ o₂ hh k s₁ s₂ A B PX QY μS νS hU hΨ a R (M₁*M₂) m
    (mul_pos hM₁ hM₂) hm hdom u v (fun _=>u) (fun _=>v) (fun _=>hu) (fun _=>hv)
    (fun _=>huB) (fun _=>hvB) hsum α (K*H/childScale) (by positivity)
    (fun i hi => (le_div_iff₀ hcs).mpr (by simpa only [mul_comm] using hchild' i hi))
  have hC (i : NearShellGridPair d) : Measurable (C i) :=
    (actualGraphChild_measurable hU hΨ a R hdom _ _ _ _ hu hv).div_const _
  have hCi (i : NearShellGridPair d) : Integrable (fun z => ‖C i z‖^2) ρ := by
    apply (integrable_const ((((μS.restrict (A i.1)).real univ*(νS.restrict (B i.2)).real univ)/m)^2)).mono' ((hC i).norm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    unfold C
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
    apply div_le_div_of_nonneg_right _ hm.le
    exact actualGraphChild_norm_le Ψ a R _ _ _ _ huB hvB z
  have hsumEnergy := nearShell_integrated_split_bound b o₁ o₂ h k s₁ s₂ ρ C
    (fun i _=>hC i) (fun i _=>hCi i)
    (fun z=>actualGraphChild Ψ a R (μS.restrict PX) (νS.restrict QY) u v z/((M₁*M₂:ℝ):ℂ)) m (M₁*M₂) hsplits.1
  rw [hμPX,hνQY] at hsumEnergy
  change (R₀^dstep*childScale)*(m/(M₁*M₂))^2*‖∫ z, nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i => C i z) ∂ρ‖ ≤ _ at hnear
  rw [←hscale] at hnear
  rw [shellNamedH_eq_actualGraph_real hS F G μ ν X Y hX hY hXS hYS hU hΨ a M₁ M₂ hdom
    Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ hP₁ hP₂ hB₁ hB₂ d hR hP]
  apply ENNReal.ofReal_le_ofReal
  change (R/P)^d*(∫ z, ‖actualGraphChild Ψ a R μS νS u v z/((M₁*M₂:ℝ):ℂ)‖^2 ∂ρ) ≤ _
  calc
    _ ≤ (R/P)^d*((m/(M₁*M₂))^2*
      (‖∫ z,nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>C i z) ∂ρ‖+
        ‖∫ z,farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>C i z) ∂ρ‖)) :=
      mul_le_mul_of_nonneg_left hsumEnergy (by positivity)
    _ = (R/P)^d*(m/(M₁*M₂))^2*‖∫ z,nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>C i z) ∂ρ‖+
      (R/P)^d*(m/(M₁*M₂))^2*‖∫ z,farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>C i z) ∂ρ‖ := by ring
    _ ≤ _ := by
      refine add_le_add hnear ?_
      simp only [C,hμA,hνB]
      exact le_rfl
end
end Falconer
