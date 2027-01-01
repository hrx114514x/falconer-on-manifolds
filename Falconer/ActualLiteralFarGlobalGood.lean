import Falconer.ActualLiteralGlobalGoodTransitions
import Falconer.ActualLiteralFarFullParentGood
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N:ℕ}

/-- Every nonzero accepted actual far pair is a globally admissible
positive child. The close witness comes from the same parent
coarse grid; its scale constant is fixed exactly 2 independent of
the absolute side length of the original root. -/
theorem actualLiteral_far_global_good
    (ctx:ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (base:ℕ) (cFar m M dmax GM GA c:ℝ) (mOrder Ncap:ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E)
    (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (hcFar:0<cFar) (hm:0 < m) (hM:0<M)
    (hdiam:2*Real.sqrt d*ctx.cube.side≤cFar/(2*M))
    (hmax:M*(2+2*Real.sqrt d*ctx.cube.side)≤dmax)
    (Z:Set E) (hRoot:suffixPhysicalCube ctx.basis ctx.origin ctx.cube⊆Z)
    (hmetric:∀ x∈Z,∀ y∈Z,m*dist x y≤ctx.distance (x,y)∧ctx.distance (x,y)≤M*dist x y)
    (mProfile:ℕ→ℝ) (err:ℝ)
    (leaves:Finset (FrostmanCube.GridLeaf d N))
    (hLower:∀ b≤N,∀ u:bCanonicalOccupiedPrefixes leaves b,
      ENNReal.ofReal (((2:ℝ)^N)^(-mProfile b-err))≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube u.val))
    (hq:0<ctx.q) (hs:0<ctx.s)
    (x:ActualLiteralFullState E V d)
    (hgood:ActualLiteralGlobalGood ctx base (cFar/(2*M)) (m*cFar/(2*M)) dmax GM GA c mOrder Ncap η L pole T x)
    (a₀ t₀ a v i b:ℕ) (hframe:x.frame=.angular a₀ t₀ a v i)
    (hwidth:a+100*ctx.q<v) (hv:v≤N) (ha₀:a₀≤a) (hvt:v≤t₀) (hslack:t₀-v≤ctx.s)
    (hsplit:a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
    (hab:a<b) (hbv:b<v)
    (P Q:List (Fin d→Bool)) (hP:P.length=b) (hQ:Q.length=b)
    (hAccepted:∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P∩literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves∧
      p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q∩literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves∧
      cFar/(2:ℝ)^b≤ctx.distance p)
    (hClose:∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P∧
      p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q∧
      dist p.1 p.2≤(2/ctx.cube.side)*(ctx.cube.side/(2:ℝ)^b)) :
    ActualLiteralGlobalGood ctx base (cFar/(2*M)) (m*cFar/(2*M)) dmax GM GA c mOrder Ncap η L pole T
      (.raw (.positive b v (i+1) P Q)) := by
  have hClose':∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P∧
      p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q∧dist p.1 p.2≤2/(2:ℝ)^b := by
    obtain ⟨p,h₁,h₂,h₃⟩ := hClose
    refine ⟨p,h₁,h₂,h₃.trans_eq ?_⟩
    field_simp [ctx.cube.pos.ne'] <;> ring
  obtain ⟨_,_,_,hp,hq',_,_,hsep,hdd⟩ :=
    actualLiteralFar_full_parent_good ctx.measure ctx.basis ctx.origin ctx.cube leaves b (hbv.le.trans hv)
      P Q hP hQ mProfile err (hLower b (hbv.le.trans hv)) Z hRoot ctx.distance cFar m M 2
      hcFar hm hM (by norm_num) hdiam hmetric hAccepted hClose'
  let y:ActualLiteralFullState E V d := .raw (.positive b v (i+1) P Q)
  have hstep:ActualNamedStep ctx.profile ctx.q ctx.s N x.frame y.frame .far := by
    rw [hframe]
    exact ActualNamedStep.far hwidth hv ha₀ hvt hslack hsplit hab hbv
  exact ActualLiteralGlobalGood.child hq hs hgood hstep hp hq'
    ⟨hsep,fun xy=>⟨(hdd xy).1,(hdd xy).2.trans hmax⟩⟩
end
end Falconer
