import Falconer.ActualSuffixProjectionFamily
import Falconer.ActualSuffixParentData

open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators
namespace Falconer
noncomputable section
open TranslatedBinCollision
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Literal named positive distance state on original half-open
parent cells with the same full original tests and class measure. -/
def suffixNamedD {d N : ℕ} (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (P Q : List (Fin d→Bool))
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w : SuffixParent b o C P × SuffixParent b o C Q → DirectionSphere E)
    (D : E×E→ℝ) (ρ : Measure E) (Cf M : ℝ) : ℝ :=
  let μ := ρ.comap ((↑):SuffixParent b o C P→E)
  let ν := ρ.comap ((↑):SuffixParent b o C Q→E)
  let G := actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P N)
    (suffixParentLeaf b o C Q N) w
  let law := ((μ.prod ν).restrict G).map (fun xy => D (xy.1,xy.2))
  (2:ℝ)^(t-a)*(M^4)⁻¹*((law.prod law) (collision ((2:ℝ)^(-(t:ℝ))) Cf 0)).toReal

/-- The selected suffix step on literal named positive original
distance states. All physical original depth-p grid geometry, full
projection tests and original measure restrictions are instantiated.
Only the actual same-phase smooth hypotheses and the fixed original
test-family construction remain, with no abstract local collision,
rectangle, group, or angular-drift hypotheses. -/
theorem actual_suffix_named_state
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (Φ : E×E → ℝ) (O U Z : Set E)
    (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U) (hcZ : Convex ℝ Z)
    (hunit : ∀ w : E, ‖w‖=1 → w∈O) (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢU))
    (zoom sep L : ℝ) (hz : 0<zoom) (hsep : 0<sep) (hL : 0≤L)
    (C : Set (FixedFrameMorseParameter E)) (w₀ : FixedFrameMorseParameter E → E)
    (D : E×E → ℝ) (hD : Measurable D)
    (hparams : ∀ x∈Z, ∀ y∈Z, x≠y → smoothPatchPhysicalMorseParameter zoom (x,y)∈C)
    (hLip : ∀ p∈C, ∀ p'∈C, dist (w₀ p) (w₀ p') ≤ L*dist p p')
    (hmax : ∀ x∈Z, ∀ y∈Z, ∀ w:E, ‖w‖=1 → Φ (w,y)-Φ (w,x)≤D (x,y))
    (htouch : ∀ x∈Z, ∀ y∈Z, x≠y →
      let w := w₀ (smoothPatchPhysicalMorseParameter zoom (x,y))
      ‖w‖=1 ∧ Φ (w,y)-Φ (w,x)=D (x,y)) :
    ∃ Kdir≥0, ∃ Kdist>0, ∃ Kloc>0,
    ∀ (ρ : Measure E) [IsFiniteMeasure ρ]
    {N : ℕ} (A : ℕ→ℝ) {q a p t i : ℕ}
    (hq : 0<q) (ht : t≤N) (hwidth : a+100*q<t)
    (hp : IsSelectedRepresentative A q N a t p) (hs : a+t<2*p)
    {R σ c J : ℝ} (hR : 1≤R) (hσ : 0≤σ) (hc : 0<c) (hJ : 0<J) (hi : (i:ℝ)≤J)
    (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
    (hPZ : SuffixParent b o C₀ P⊆Z) (hQZ : SuffixParent b o C₀ Q⊆Z)
    (hseparated : ∀ x∈SuffixParent b o C₀ P, ∀ y∈SuffixParent b o C₀ Q,
      sep*(2:ℝ)^(-(a:ℝ))≤dist y x)
    (w : SuffixParent b o C₀ P×SuffixParent b o C₀ Q→DirectionSphere E)
    (hw : ∀ xy, (w xy:E)=w₀ (smoothPatchPhysicalMorseParameter zoom (xy.1,xy.2)))
    (PT : FullAnchorTests (SuffixAnchorIndex d) E)
    (hPT : ∀ j, PT.radius j=suffixProjectionRadius R σ c j)
    (prof : ℕ→ℕ→ℝ) (hprof : 0≤prof p t)
    (hodd : ∀ j (v : DirectionSphere E), suffixProjectionCovector Φ b o C₀ j (-v) =
      -suffixProjectionCovector Φ b o C₀ j v)
    (hgap : ∀ n j (v u : DirectionSphere E), dist v u<4*suffixProjectionRadius R σ c j →
      ∀ xy∈suffixProjectionDomain b o C₀ j,
      ‖suffixProjectionCovector Φ b o C₀ j u (xy.1-xy.2)-
        suffixProjectionCovector Φ b o C₀ j v (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j)
    (hsmall : Kdir*(2:ℝ)^(((a:ℝ)-p)/2)<4*c)
    (r : ℕ) (hr : 1≤r) (Ctest M : ℝ)
    (hr' : Kdist+1≤(r:ℝ)-1) (hCtest : (2*(r:ℝ))≤Ctest) (hM : 0<M),
    let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C₀ ρ R σ J c hc prof hodd hgap)
    suffixNamedD (N:=N) A q a t i b o C₀ P Q F w D ρ Ctest M ≤
      (((2*⌈Ctest⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*Kloc*prof p t *
        suffixNamedD (N:=N) A q a p (i+1) b o C₀ P Q F w D ρ Ctest M := by
  let cell := 2*(Real.sqrt d+1)*C₀.side
  have hcell : 0<cell := by dsimp [cell]; have h := C₀.pos; positivity
  obtain ⟨Kdir,hKdir,Kdist,hKdist,Kloc,hKloc,HK⟩ :=
    actual_suffix_physical_depth_state Φ O U Z hO hU hZ hZU hcZ hunit hΦ
      zoom sep cell L hz hsep hcell hL C w₀ D hD hparams hLip hmax htouch
  refine ⟨Kdir,hKdir,Kdist,hKdist,Kloc,hKloc,?_⟩
  intro ρ instρ N A q a p t i hq ht hwidth hp hs R σ c J hR hσ hc hJ hi P Q hP hQ hPZ hQZ hsepPQ w hw PT hPT prof hprof hodd hgap hsmall r hr Ctest M hr' hCtest hM
  dsimp only
  let X := SuffixParent b o C₀ P
  let Y := SuffixParent b o C₀ Q
  let f : X→E := Subtype.val
  let g : Y→E := Subtype.val
  have hmeasP : MeasurableSet (SuffixParent b o C₀ P) := suffixPhysicalCube_measurable b o _
  have hmeasQ : MeasurableSet (SuffixParent b o C₀ Q) := suffixPhysicalCube_measurable b o _
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe hmeasP
  have hg : MeasurableEmbedding g := MeasurableEmbedding.subtype_coe hmeasQ
  let leafX := suffixParentLeaf b o C₀ P N
  let leafY := suffixParentLeaf b o C₀ Q N
  let μ := ρ.comap f
  let ν := ρ.comap g
  let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C₀ ρ R σ J c hc prof hodd hgap)
  have hRad (desc : MaskDescriptor) (z : List (Fin d→Bool)) :
      F.radius (desc,z)=c/directionTestScale R σ desc.2.1 := by
    exact suffixMixed_radius_actual PT _ R σ c hPT (fun _ => rfl) (desc,z)
  have hmar := selecting_inner_margins hq hp.1
  have hap : a≤p := by omega
  have hpt : p≤t := by omega
  have hpN : p≤N := hpt.trans ht
  have hXmem := suffixParentLeaf_mem b o C₀ P N
  have hYmem := suffixParentLeaf_mem b o C₀ Q N
  have hXmeasure := suffixDepthPrefix_fibre_measurable b o C₀ f hf.measurable leafX hXmem p hpN
  have hYmeasure := suffixDepthPrefix_fibre_measurable b o C₀ g hg.measurable leafY hYmem p hpN
  let G := actualSuffixTestRelation A q a t i F leafX leafY w
  let I := suffixWitnessIndex (fun x => suffixDepthPrefix (p:=p) (leafX x))
    (fun y => suffixDepthPrefix (p:=p) (leafY y)) G
  let centre (j:I) := suffixPhysicalCentre b o (C₀.descend ((leafY (suffixWitnessPoint j).2).val.take p))
  have H := HK f g hf hg A hq ht hwidth hp hs hR hσ hc hJ hi F hRad leafX leafY
    hXmeasure hYmeasure w hw μ ν hsmall r hr Ctest Ctest (prof p t) M hr'
    (le_trans (by positivity) hCtest) hCtest hprof hM centre
  apply H
  · intro j
    exact suffix_canonical_witness_geometry b o C₀ Z f g leafX leafY hXmem hYmem
      a p hap hpN hsep P Q (suffixParentLeaf_prefix b o C₀ P N a hP (hap.trans hpN))
      (suffixParentLeaf_prefix b o C₀ Q N a hQ (hap.trans hpN)) hPZ hQZ hsepPQ G j
  · intro j hj
    let z := (suffixDepthPrefix (p:=p) (leafY (suffixWitnessPoint j).2))
    let Y' := suffixPhysicalCube b o (C₀.descend z.val)
    have hz : z=(j.val.2) := (suffixWitnessPoint_mem j).2.2
    have hsub : Y'⊆Y := suffixParentLeaf_descendant b o C₀ Q N a p hQ hap hpN (suffixWitnessPoint j).2
    have hEq : g '' suffixWitnessY j=Y' := by
      change g '' {y | suffixDepthPrefix (p:=p) (leafY y)=j.val.2}=Y'
      rw [← hz]
      exact suffix_parent_fibre_image b o C₀ Y p hpN leafY hYmem z hsub
    have hzlen : z.val.length=p := by
      change ((leafY (suffixWitnessPoint j).2).val.take p).length=p
      rw [List.length_take,(leafY (suffixWitnessPoint j).2).property,Nat.min_eq_left hpN]
    have hfull := suffixMixed_projection_bound Φ b o C₀ ρ R σ J c hc prof hodd hgap
      PT i p t hpt z.val hzlen (w (suffixWitnessPoint j)) hj
    have cost := suffix_parent_projection_cost ρ Y Y' hmeasQ (suffixPhysicalCube_measurable b o _)
      hsub (fderiv ℝ (fun u => Φ ((w (suffixWitnessPoint j):E),u)) (centre j))
      (directionTestWidth R σ J i t) (prof p t*((2:ℝ)^(t-p))⁻¹) hfull
    dsimp only
    rw [hEq]
    exact cost
end
end Falconer
