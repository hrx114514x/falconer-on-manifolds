import Falconer.ActualSuffixLocalFromTest
import Falconer.ActualSuffixDistanceVariation
import Falconer.ActualSuffixDirectionDrift
import Falconer.ActualSuffixDepthState

open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators
namespace Falconer
noncomputable section
open TranslatedBinCollision
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The geometric properties of a single original separated depth-p
product, with its actual witness and actual second-cell centre. -/
structure SuffixPhysicalCellGeometry (Z X Y : Set E) (a p : ℕ)
    (sep cell : ℝ) (x₀ y₀ z : E) : Prop where
  Xsub : X⊆Z
  Ysub : Y⊆Z
  xmem : x₀∈Z
  ymem : y₀∈Z
  zmem : z∈Z
  sep_bound : sep*(2:ℝ)^(-(a:ℝ))≤dist y₀ x₀
  offdiag : ∀ x∈X, ∀ y∈Y, x≠y
  offcentre : ∀ x∈X, x≠z
  close : ∀ x∈X, ∀ y∈Y, dist x x₀+dist y y₀≤cell*(2:ℝ)^(-(p:ℝ))
  close_z : ∀ x∈X, dist x x₀+dist z y₀≤cell*(2:ℝ)^(-(p:ℝ))
  close_zy : ∀ y∈Y, dist z y≤cell*(2:ℝ)^(-(p:ℝ))

/-- The physical suffix reduction at the actual selected right-hand
anchor. The uniform constants depend only on the original compact
common phase and chart, not on scales, measures or witnesses.
All group and buffer estimates and the local Taylor transfer are proved.
The only remaining cell inputs are the actual original grid geometry
and the full original projection-test membership implication. -/
theorem actual_suffix_physical_depth_state
    (Φ : E×E → ℝ) (O U Z : Set E)
    (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U) (hcZ : Convex ℝ Z)
    (hunit : ∀ w : E, ‖w‖=1 → w∈O) (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢU))
    (zoom sep cell L : ℝ) (hz : 0<zoom) (hsep : 0<sep) (hcell : 0<cell) (hL : 0≤L)
    (C : Set (FixedFrameMorseParameter E)) (w₀ : FixedFrameMorseParameter E → E)
    (D : E×E → ℝ) (hD : Measurable D)
    (hparams : ∀ x∈Z, ∀ y∈Z, x≠y → smoothPatchPhysicalMorseParameter zoom (x,y)∈C)
    (hLip : ∀ p∈C, ∀ p'∈C, dist (w₀ p) (w₀ p') ≤ L*dist p p')
    (hmax : ∀ x∈Z, ∀ y∈Z, ∀ w:E, ‖w‖=1 → Φ (w,y)-Φ (w,x)≤D (x,y))
    (htouch : ∀ x∈Z, ∀ y∈Z, x≠y →
      let w := w₀ (smoothPatchPhysicalMorseParameter zoom (x,y))
      ‖w‖=1 ∧ Φ (w,y)-Φ (w,x)=D (x,y)) :
    ∃ Kdir≥0, ∃ Kdist>0, ∃ Kloc>0,
    ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X→E) (g : Y→E) (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    {d N : ℕ} (A : ℕ→ℝ) {q a p t i : ℕ}
    (hq : 0<q) (ht : t≤N) (hwidth : a+100*q<t)
    (hp : IsSelectedRepresentative A q N a t p) (hs : a+t<2*p)
    {R σ c J : ℝ} (hR : 1≤R) (hσ : 0≤σ) (hc : 0<c) (hJ : 0<J) (hi : (i:ℝ)≤J)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (hRad : ∀ desc z, F.radius (desc,z)=c/directionTestScale R σ desc.2.1)
    (leafX : X → FrostmanCube.GridLeaf d N) (leafY : Y → FrostmanCube.GridLeaf d N)
    (hX : ∀ z, MeasurableSet {x | suffixDepthPrefix (p:=p) (leafX x)=z})
    (hY : ∀ z, MeasurableSet {y | suffixDepthPrefix (p:=p) (leafY y)=z})
    (w : X×Y→DirectionSphere E)
    (hw : ∀ xy, (w xy:E)=w₀ (smoothPatchPhysicalMorseParameter zoom (f xy.1,g xy.2)))
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsmall : Kdir*(2:ℝ)^(((a:ℝ)-p)/2)<4*c)
    (r : ℕ) (hr : 1≤r) (Cf Cc Q M : ℝ)
    (hr' : Kdist+1≤(r:ℝ)-1) (hCf : 0≤Cf) (hCc : (2*(r:ℝ))≤Cc)
    (hQ : 0≤Q) (hM : 0<M),
    let G := actualSuffixTestRelation A q a t i F leafX leafY w
    let H := actualSuffixTestRelation A q a p (i+1) F leafX leafY w
    let I := suffixWitnessIndex (fun x => suffixDepthPrefix (p:=p) (leafX x))
      (fun y => suffixDepthPrefix (p:=p) (leafY y)) G
    ∀ centre : I→E,
    (∀ j : I, SuffixPhysicalCellGeometry Z (f '' suffixWitnessX j)
      (g '' suffixWitnessY j) a p sep cell (f (suffixWitnessPoint j).1)
      (g (suffixWitnessPoint j).2) (centre j)) →
    (∀ j : I, w (suffixWitnessPoint j)∈F.good i
      ((p,t-p,true),(leafY (suffixWitnessPoint j).2).val.take p) →
      let B := fderiv ℝ (fun u => Φ ((w (suffixWitnessPoint j):E),u)) (centre j)
      let Y' := g '' suffixWitnessY j
      ((ν.map g).prod (ν.map g)) {xy∈Y'×ˢY' | |B (xy.1-xy.2)|≤directionTestWidth R σ J i t} ≤
        ENNReal.ofReal (Q*((2:ℝ)^(t-p))⁻¹*((ν.map g) Y').toReal^2)) →
    let D' := fun xy : X×Y => D (f xy.1,g xy.2)
    let target := ((μ.prod ν).restrict G).map D'
    let coarse := ((μ.prod ν).restrict H).map D'
    (2:ℝ)^(t-a)*(M^4)⁻¹*((target.prod target) (collision ((2:ℝ)^(-(t:ℝ))) Cf 0)).toReal ≤
      (((2*⌈Cf⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*Kloc*Q *
        ((2:ℝ)^(p-a)*(M^4)⁻¹*((coarse.prod coarse) (collision ((2:ℝ)^(-(p:ℝ))) Cc 0)).toReal) := by
  obtain ⟨Kdir,hKdir,HKdir⟩ := actual_suffix_direction_drift zoom sep cell L hz hsep hcell hL Z C w₀ hparams hLip
  obtain ⟨Kdist,hKdist,HKdist⟩ := actual_suffix_distance_variation Φ O U Z hO hU hZ hZU hunit hΦ D hmax
    (fun x hx y hy hxy => ⟨_,htouch x hx y hy hxy⟩)
  obtain ⟨Kloc,hKloc,HKloc⟩ := actual_suffix_local_from_test Φ O U Z hO hU hZ hZU hcZ hunit hΦ
    zoom sep cell L hz hsep hcell hL C w₀ D hD hparams hLip hmax htouch
  refine ⟨Kdir,hKdir,Kdist*cell,by positivity,Kloc,hKloc,?_⟩
  intro X Y instX instY f g hf hg d N A q a p t i hq ht hwidth hp hs R σ c J hR hσ hc hJ hi F hRad leafX leafY hX hY w hw μ ν instμ instν hsmall r hr Cf Cc Q M hr' hCf hCc hQ hM
  dsimp only
  intro centre hgeom hproj
  have hmar := selecting_inner_margins hq hp.1
  have hap : a≤p := by omega
  have hpt : p≤t := by omega
  let G := actualSuffixTestRelation A q a t i F leafX leafY w
  let I := suffixWitnessIndex (fun x => suffixDepthPrefix (p:=p) (leafX x))
      (fun y => suffixDepthPrefix (p:=p) (leafY y)) G
  let D' := fun xy : X×Y => D (f xy.1,g xy.2)
  have hD' : Measurable D' := hD.comp (hf.measurable.prodMap hg.measurable)
  apply actual_suffix_depth_state A hq hap hpt hR hσ hc hKdir F hRad leafX leafY hX hY w μ ν D' hD'
    hsmall r hr (Kdist*cell) Cf Cc Kloc Q M hr' hCf hCc hKloc.le hQ hM
  · intro j x hx y hy
    let B := hgeom j
    have hx' : f x∈f '' suffixWitnessX j := ⟨x,hx,rfl⟩
    have hy' : g y∈g '' suffixWitnessY j := ⟨y,hy,rfl⟩
    change dist (w (x,y):E) (w (suffixWitnessPoint j):E) ≤ _
    rw [hw,hw]
    exact HKdir a p _ (B.Xsub hx') _ (B.Ysub hy') _ B.xmem _ B.ymem B.sep_bound
      (B.offdiag _ hx' _ hy') (B.close _ hx' _ hy')
  · intro j x hx y hy
    let B := hgeom j
    have hx' : f x∈f '' suffixWitnessX j := ⟨x,hx,rfl⟩
    have hy' : g y∈g '' suffixWitnessY j := ⟨y,hy,rfl⟩
    have hne : f (suffixWitnessPoint j).1 ≠ g (suffixWitnessPoint j).2 := by
      intro he; have H := B.sep_bound; rw [he,dist_self] at H
      exact (not_le_of_gt (by positivity : 0<sep*(2:ℝ)^(-(a:ℝ)))) H
    refine (HKdist _ (B.Xsub hx') _ (B.Ysub hy') _ B.xmem _ B.ymem
      (B.offdiag _ hx' _ hy') hne).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (B.close _ hx' _ hy') hKdist.le
  · intro j
    let B := hgeom j
    have hS := (suffixWitness_measurable hX hY j).1
    have hT := (suffixWitness_measurable hX hY j).2
    dsimp only
    rw [suffix_embedded_cell_law μ ν hf hg _ _ hS hT D hD]
    have hwit := (suffixWitnessPoint_mem j).1
    have hgood := actual_suffix_selected_projection A hq ht hwidth hp hs F leafX leafY w _ hwit
    have H := hproj j hgood
    rw [hw] at H
    have Hloc := HKloc a p t (by omega) _ _ (hf.measurableSet_image.mpr hS) (hg.measurableSet_image.mpr hT)
      B.Xsub B.Ysub _ _ _ B.xmem B.ymem B.zmem B.sep_bound B.offdiag B.offcentre
      B.close B.close_z B.close_zy (μ.map f) (ν.map g) (Q*((2:ℝ)^(t-p))⁻¹)
      (directionTestWidth R σ J i t) (by positivity)
      (suffix_projection_unit_le_width hR hσ hJ hi t) H
    simpa only [mul_assoc] using Hloc

end
end Falconer
