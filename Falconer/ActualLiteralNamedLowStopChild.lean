import Falconer.ActualLiteralNamedCarrier
import Falconer.ActualNamedTerminal

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
open TranslatedBinCollision
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

/-- A zero-width positive interval contains no original descriptors. -/
theorem listedMaskDescriptors_refl (A : ℕ→ℝ) (q N a : ℕ) :
    listedMaskDescriptors A q N a a=∅ := by
  ext desc
  simp only [Finset.not_mem_empty,iff_false]
  intro hd
  obtain ⟨b,u,hb,hu,ho,_⟩ := (mem_listedMaskDescriptors_iff A q N a a desc).mp hd
  have H := ho.1.1
  omega

/-- At a terminal equal-depth positive state, the actual original
distance collision is the entire product when the fixed cutoff
covers the original normalized distance range. Its named energy
is exactly the squared product of actual model mass ratios. -/
theorem actualLiteralNamedLow_stop_child_eq
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (a i : ℕ) (P Q : List (Fin d→Bool)) (hM : 0<ctx.mass a)
    (hD : Measurable ctx.distance) (dmin dmax : ℝ)
    (hsep : ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
      dmin≤(2:ℝ)^a*ctx.distance (xy.1,xy.2) ∧ (2:ℝ)^a*ctx.distance (xy.1,xy.2)≤dmax)
    (hC : dmax-dmin≤ctx.cutoff) :
    ctx.positiveEnergy a a i P Q =
      ((ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P)/ctx.mass a)*
        (ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q)/ctx.mass a))^2 := by
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let f : X→E := Subtype.val
  let g : Y→E := Subtype.val
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe (suffixPhysicalCube_measurable _ _ _)
  have hg : MeasurableEmbedding g := MeasurableEmbedding.subtype_coe (suffixPhysicalCube_measurable _ _ _)
  let μ := ctx.measure.comap f
  let ν := ctx.measure.comap g
  have hμ : μ univ=ctx.measure X := by rw [show μ=ctx.measure.comap f from rfl,hf.comap_apply]; simp [f,X]
  have hν : ν univ=ctx.measure Y := by rw [show ν=ctx.measure.comap g from rfl,hg.comap_apply]; simp [g,Y]
  let G := actualSuffixTestRelation ctx.profile ctx.q a a i ctx.tests
    (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N)
    (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)
  have hG : G=univ := by
    ext xy
    simp [G,actualSuffixTestRelation,listedMaskDescriptors_refl]
  let D' : X×Y→ℝ := fun xy=>ctx.distance (xy.1,xy.2)
  have hD' : Measurable D' := hD.comp (hf.measurable.prodMap hg.measurable)
  let S := collision ((2:ℝ)^(-(a:ℝ))) ctx.cutoff 0
  have hS : (Prod.map D' D') ⁻¹' S=univ := by
    ext z
    refine ⟨fun _=>mem_univ _,fun _=>?_⟩
    change |D' z.1-D' z.2-0|≤ctx.cutoff*(2:ℝ)^(-(a:ℝ))
    rw [sub_zero,Real.rpow_neg (by norm_num),Real.rpow_natCast,←div_eq_mul_inv]
    have hP : 0<(2:ℝ)^a := by positivity
    apply (le_div_iff₀ hP).mpr
    rw [←abs_of_pos hP,←abs_mul]
    apply abs_le.mpr
    obtain ⟨h₁,h₂⟩ := hsep z.1
    obtain ⟨h₃,h₄⟩ := hsep z.2
    dsimp [D'] at *
    constructor <;> nlinarith
  have hLaw : ((((μ.prod ν).map D').prod ((μ.prod ν).map D')) S).toReal =
      ((ctx.measure.real X)*(ctx.measure.real Y))^2 := by
    rw [Measure.map_prod_map _ _ hD' hD',Measure.map_apply (hD'.prodMap hD') (measurableSet_collision _ _ _),hS]
    rw [←univ_prod_univ,Measure.prod_prod]
    rw [show (μ.prod ν) univ=μ univ*ν univ by rw [←univ_prod_univ,Measure.prod_prod]]
    rw [hμ,hν,ENNReal.toReal_mul,ENNReal.toReal_mul]
    rw [pow_two]
    rfl
  unfold ActualLiteralNamedContext.positiveEnergy suffixNamedD
  change (2:ℝ)^(a-a)*(ctx.mass a^4)⁻¹*(((((μ.prod ν).restrict G).map D').prod
    (((μ.prod ν).restrict G).map D')) S).toReal =
    ((ctx.measure.real X/ctx.mass a)*(ctx.measure.real Y/ctx.mass a))^2
  rw [hG,Measure.restrict_univ,Nat.sub_self,pow_zero,one_mul,hLaw]
  field_simp [hM.ne'] <;> ring <;> simp

end
end Falconer
